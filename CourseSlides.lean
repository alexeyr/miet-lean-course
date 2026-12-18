import VersoSlides

namespace CourseSlides

@[role]
meta def leanResult : Verso.Doc.Elab.RoleExpanderOf Unit
  | _, contents => VersoSlides.classRole ⟨#["lean-result"]⟩ contents

@[role]
meta def leanInput : Verso.Doc.Elab.RoleExpanderOf Unit
  | _, contents => VersoSlides.classRole ⟨#["lean-input"]⟩ contents

/-- Repeat a tactic from a proof on the same slide with its elaborated token information. -/
@[role]
meta def leanTactic : Verso.Doc.Elab.RoleExpanderOf Unit
  | _, #[arg] => do
    let some { content := snippet, .. } := Lean.Doc.CodeView.of arg
      | Lean.throwErrorAt arg "Expected an inline tactic"
    let html := Lean.Html.element "code" #[("class", "lean-tactic hl lean inline")]
      (.text snippet.getVersoCode)
    ``(Verso.Doc.Inline.other (VersoSlides.InlineExt.ofHtml $(Lean.quote html)) #[])
  | _, _ => Lean.throwError "Expected one inline tactic"

@[directive]
meta def answerStep : Verso.Doc.Elab.DirectiveExpanderOf Unit
  | _, contents => VersoSlides.«class» ⟨#["answer-step"]⟩ contents

def config (dir : System.FilePath) : VersoSlides.Config :=
  { theme := "dracula", slideNumber := true, transition := "none",
    outputDir := dir, width := 1600, height := 900,
    -- Reuse the elaborated query results when an operator has a unique
    -- documentation target on the current slide.
    extraHead := #[.element "script" #[] (.raw "
      document.addEventListener('DOMContentLoaded', () => {
        for (const slide of document.querySelectorAll('.reveal .slides section:not(:has(section))')) {
          for (const inline of slide.querySelectorAll('code.lean-tactic')) {
            const keyword = Array.from(slide.querySelectorAll('code.block .keyword[data-verso-hover]'))
              .find(token => token.textContent === inline.textContent);
            if (keyword) {
              inline.replaceChildren(keyword.cloneNode(true));
              continue;
            }
            for (const tactic of slide.querySelectorAll('code.block .tactic')) {
              const snippet = tactic.cloneNode(true);
              snippet.querySelectorAll('.tactic-state').forEach(state => state.remove());
              if (snippet.textContent !== inline.textContent) continue;
              inline.replaceChildren(...snippet.childNodes);
              break;
            }
          }
          const targets = new Map();
          for (const token of slide.querySelectorAll('.command-output .const[data-verso-hover]')) {
            const symbol = token.textContent;
            const id = token.dataset.versoHover;
            targets.set(symbol, targets.has(symbol) && targets.get(symbol) !== id ? null : id);
          }
          // Verso renders the neighborhood notation as unknown. Use its
          // elaborated declaration on this slide when one is available.
          const nhds = slide.querySelector('.const[data-binding=const-nhds][data-verso-hover]');
          if (nhds && !targets.has('𝓝')) targets.set('𝓝', nhds.dataset.versoHover);
          for (const token of slide.querySelectorAll('code :is(.operator, .unknown):not([data-verso-hover])')) {
            const id = targets.get(token.textContent);
            if (id) token.dataset.versoHover = id;
          }
        }
      });
    ")],
    extraCss := #[{
      filename := "lecture.css"
      contents := ⟨"
        .reveal {
          font-size: 32px; font-family: Verdana, Arial, sans-serif;
          --verso-code-keyword-color: #ff79c6;
          --verso-code-const-color: #8be9fd;
          --verso-code-var-color: #50fa7b;
          --verso-code-comment-color: #a5accb;
        }
        .reveal .slides code.hl.lean.inline { background-color: var(--r-background-color); }
        .reveal code.lean-tactic .tactic { vertical-align: baseline; }
        .reveal .slides section { text-align: left; }
        .reveal .slides h1, .reveal .slides h2 {
          font-family: inherit; font-size: 1.48em; font-weight: normal;
          text-transform: none; color: var(--r-heading-color);
        }
        .reveal .lean-result code { color: var(--verso-code-var-color); font-family: monospace; }
        .reveal section:has(.lean-result) .command-output { display: none; }
        .reveal .slides pre:not(.code-with-panel pre),
        .reveal .slides code.hl.lean.block,
        .reveal .slides .info-panel { font-size: 32px; }
        .reveal .code-with-panel { --code-ratio: 7fr; --panel-ratio: 3fr; }
        .reveal .code-with-panel > code.hl.lean.block { padding-inline: .5em; }
        .reveal .slides .code-with-panel .token[data-verso-hover]:hover {
          background-color: #44475a;
        }
        .reveal .lean-input code { color: var(--verso-code-var-color); font-weight: bold; }
        .reveal p { margin: .32em 0; }
        .reveal .slides p.fragment { transition: none; will-change: auto; }
        .reveal-print .code-with-panel { display: block; }
        .reveal-print .code-with-panel > code.hl.lean.block { width: 100%; }
        .reveal-print .code-with-panel .panel-cell,
        .reveal-print .code-with-panel .panel-divider { display: none; }
      "⟩ }] }

end CourseSlides
