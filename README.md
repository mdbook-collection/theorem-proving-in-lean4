# Theorem Proving in Lean 4 (mdBook Edition)

This repository contains an **mdBook** conversion of *Theorem Proving in Lean 4*.

## Attribution & Upstream Source

- **Title**: *Theorem Proving in Lean 4*
- **Authors**: Jeremy Avigad, Leonardo de Moura, Soonho Kong, and Sebastian Ullrich, with contributions from the Lean Community
- **Upstream Repository**: https://github.com/leanprover/theorem_proving_in_lean4
- **License**: Apache License, Version 2.0 — see [LICENSE](LICENSE)

## Modifications

This edition preserves the existing Verso text and examples and adapts navigation, links and compiler output for mdBook. Use `verso2mdbook` to export a new edition from upstream.

## Rendering Locally

```bash
mdbook serve --dest-dir "$(mktemp -d)"
```
