# Installing proof-tools and opening a tutorial

This page is for someone who has not used Lean before and wants to open
one of the tutorials of this repository in VS Code, with the proof trees
drawn in the editor's side panel (the *infoview*). It takes the GLS
tutorial as the example; the other calculi in `calculi/` are installed
the same way.

Everything here is core Lean 4: no Mathlib, so no large download of
compiled libraries.

## 1. What you need

- **git**, to fetch the repository.
- **elan**, the Lean version manager. It installs the Lean toolchain a
  project asks for, and the build tool `lake` with it.
- **VS Code** with the **Lean 4** extension (publisher: leanprover).

### elan

On macOS or Linux, in a terminal:

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

then open a new terminal so that `~/.elan/bin` is on your `PATH`. On
Windows, follow the instructions at
<https://lean-lang.org/install/>, which also cover VS Code.

You do not choose a Lean version yourself: each Lean project in this
repository has a file `lean-toolchain` that names it
(`leanprover/lean4:v4.31.0`), and elan downloads that version the first
time you build. Later Lean versions are not tested here and may fail to
build.

### VS Code and the Lean 4 extension

Install VS Code from <https://code.visualstudio.com/>, open the
Extensions view, search for **Lean 4** and install it. Its *Getting
started* page can also install elan for you.

## 2. Fetch and build

```bash
git clone https://github.com/fairflow/proof-tools
```

```bash
cd proof-tools/calculi/GLS && lake build
```

The first build downloads Lean v4.31.0 and then compiles the
proof-tools library and the GLS development: on an Apple-silicon Mac,
from a fresh clone, the compiling took about three minutes (the
toolchain download comes on top). Later builds only recompile what
changed. The build prints a few warnings; they are expected, and the
last line should read `Build completed successfully`.

## 3. Open the tutorial

1. In VS Code, **File → Open Folder…** and choose `proof-tools/calculi/GLS`
   (the folder that holds `lakefile.toml`). Opening the folder of the
   calculus, not the top of the repository, is what lets the extension
   find the right project.
2. Open `Play/GLSTutorial.lean`. The infoview opens beside it (if it does
   not: the command palette, **Lean 4: Infoview: Toggle Infoview**).
3. Put the cursor on a line such as `#walk lob`. The infoview draws the
   derivation `lob` at its root and offers the motions from there
   (`down 0`, `up`, `left`, `right`, `top`); clicking one writes it into
   the file and moves the view.
4. Read the tutorial itself beside the file:
   [`calculi/GLS/tutorial.md`](../calculi/GLS/tutorial.md). The graded
   exercises are in `Play/GLSExercises.lean`.

The tutorial's section 0 gives the build commands in the form used on
the author's machine; the two commands of section 2 above are the same
thing for a fresh clone.

## 4. If something goes wrong

- **"unknown package" or a wrong Lean version in VS Code.** Check that
  you opened `calculi/GLS` as the folder, then run **Lean 4: Restart
  Server** from the command palette.
- **The infoview shows nothing.** It shows the state at the cursor: put
  the cursor at the end of a `#walk` line or inside a proof.
- **The build fails after you changed `lean-toolchain`.** Put it back to
  `leanprover/lean4:v4.31.0`.

## The other calculi

| Folder | Calculus | Tutorial |
|---|---|---|
| `calculi/GLS` | sequent calculus for the provability logic GL | [`tutorial.md`](../calculi/GLS/tutorial.md) |
| `calculi/DILL` | dual intuitionistic linear logic | [`tutorial.md`](../calculi/DILL/tutorial.md) |
| `calculi/DILL/PiDILL` | the π-calculus typed by DILL (built in `calculi/DILL` with `lake build PiDILL`) | [`tutorial.md`](../calculi/DILL/PiDILL/tutorial.md) |
| `calculi/MALL` | multiplicative-additive linear logic | [`tutorial.md`](../calculi/MALL/tutorial.md) |
| `calculi/BrunnlerK` | Brünnler's nested sequents for modal logic K | `Play/` |

Each is built with `cd proof-tools/calculi/<folder> && lake build` and
opened as its own folder in VS Code.
