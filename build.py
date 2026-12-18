"""Build every registered lecture, or regenerate the student examples on their own."""

import argparse
import base64
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parent


def extract_examples(source, number):
    preamble, document = source.read_text(encoding="utf-8").split("\n#doc ", 1)
    imports = [line for line in preamble.splitlines()
               if line.startswith("import ") and line != "import CourseSlides"]
    modules = " ".join(line.removeprefix("import ") for line in imports)
    parts = ["\n".join(imports)]
    sections = re.split(r"^# (.+)$", document, flags=re.M)
    title = sections[1]
    parts.extend([f"/-! # Лекция {number}. {title}\n\n"
                  f"Чтобы подготовить примеры, выполните в папке курса:\n"
                  f"`lake exe cache get {modules}`.\n"
                  "Поставьте курсор на команду или шаг доказательства.\n-/",
                  f"namespace Lecture{number}"])
    for slide, (heading, body) in enumerate(zip(sections[1::2], sections[2::2]), start=1):
        blocks = []
        for match in re.finditer(r"^```lean\b([^\n]*)\n(.*?)^```[ \t]*$", body, re.M | re.S):
            flags = match[1].split()
            code = match[2].rstrip()
            code = re.sub(r"(?m)^[ \t]*-- !fragment\b[^\n]*\n", "", code)
            code = re.sub(r"/- !fragment(?: \d+)? -/|/- !end fragment -/", "", code)
            if "-show" in flags:
                if not code.startswith("-- Для файла примеров\n"):
                    continue
                code = code.split("\n", 1)[1]
            if "+error" in flags:
                code = "\n".join("-- " + line for line in code.splitlines())
            code = code.replace("/- !hide -/ ", "").replace(" /- !end hide -/", "").rstrip()
            blocks.append(code)
        if blocks:
            parts.append(f"-- Слайд {slide}. {heading}\n" + "\n\n".join(blocks))
    parts.append(f"end Lecture{number}\n")
    return "\n\n".join(parts)


def bundle_offline_docs(directory):
    # Verso's panel, tooltip and lightbox all fetch the same relative URL.
    # A data URL can also be fetched when index.html is opened from disk.
    docs = base64.b64encode((directory / "-verso-docs.json").read_bytes()).decode("ascii")
    index = directory / "index.html"
    html = index.read_text(encoding="utf-8")
    link = f'<link id="verso-docs" href="data:application/json;base64,{docs}">'
    index.write_text(html.replace("<head>", "<head>" + link, 1), encoding="utf-8")
    for name in ("panel.js", "highlighting.js", "lightbox.js"):
        path = directory / "lib" / name
        js = path.read_text(encoding="utf-8")
        js = js.replace('fetch("-verso-docs.json")', 'fetch(document.getElementById("verso-docs").href)')
        path.write_text(js, encoding="utf-8")


def export_pdf(index, output):
    try:
        from playwright.sync_api import sync_playwright
    except ModuleNotFoundError:
        raise SystemExit("Install Playwright for PDF export (see README), or use --no-pdf.") from None
    with sync_playwright() as playwright, tempfile.TemporaryDirectory(dir=output.parent, prefix="temp_pdf_") as tmp:
        browser = playwright.chromium.launch(channel="chrome")
        page = browser.new_page(viewport={"width": 1600, "height": 900})
        page.add_init_script("document.addEventListener('pdf-ready', () => window.pdfReady = true, true)")
        page.goto(index.as_uri() + "?print-pdf&pdfSeparateFragments=true")
        page.wait_for_function("window.pdfReady === true")
        page.evaluate("document.fonts.ready")
        pdf = Path(tmp) / "slides.pdf"
        page.pdf(path=pdf, prefer_css_page_size=True, print_background=True)
        browser.close()
        pdf.replace(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples-only", action="store_true")
    parser.add_argument("--no-pdf", action="store_true", help="build slides without printing a PDF")
    args = parser.parse_args()
    with (ROOT / "lakefile.toml").open("rb") as config:
        targets = tomllib.load(config)["lean_exe"]
    lectures = sorted(int(m[1]) for target in targets
                      if (m := re.fullmatch(r"lecture(\d+)-slides", target["name"])))
    if not lectures:
        parser.error("No lectureN-slides targets in lakefile.toml")
    for number in lectures:
        entry = ROOT / f"лекция{number}_слайды.lean"
        (module,) = re.findall(r"^import «([^»]+)»$", entry.read_text(encoding="utf-8"), re.M)
        if not args.examples_only:
            subprocess.run(["lake", "exe", f"lecture{number}-slides"], cwd=ROOT, check=True)
            bundle_offline_docs(ROOT / f"лекция{number}_слайды")
            if not args.no_pdf:
                export_pdf(ROOT / f"лекция{number}_слайды/index.html", ROOT / f"лекция{number}.pdf")
        examples = extract_examples(ROOT / f"{module}.lean", number)
        dest = ROOT / f"лекция{number}_примеры.lean"
        if not dest.exists() or dest.read_text(encoding="utf-8") != examples:
            dest.write_text(examples, encoding="utf-8", newline="\n")
        subprocess.run(["lake", "env", "lean", dest.name], cwd=ROOT, check=True)


if __name__ == "__main__":
    main()
