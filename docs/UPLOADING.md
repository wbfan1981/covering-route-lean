# Public GitHub checklist

1. Confirm `LICENSE` (Apache License 2.0) and `NOTICE.md` are present at the repository root.
2. From a clean checkout (or after extracting the archive), run:
   ```sh
   lake exe cache get
   scripts/verify.sh
   python3 scripts/verify-public-text.py
   ```
3. Inspect `scripts/verify.sh` and the tracked files, including hidden files
   (`.gitignore` and `.github/workflows/lean.yml`).
4. Create a GitHub repository under your account, then push this directory:

   ```sh
   git init
   git add .
   git commit -m "Add Lean 4 formalization for planar covering-route scaling"
   git branch -M main
   git remote add origin https://github.com/wbfan1981/covering-route-lean.git
   git push -u origin main
   ```
5. Confirm the GitHub Actions Lean workflow has finished successfully before
   displaying a passing hosted CI badge.
6. Upload the companion paper separately; this Lean repository does not contain
   the manuscript TeX source or simulation figures.
