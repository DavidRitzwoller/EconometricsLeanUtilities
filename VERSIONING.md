# Versioning

Development commits keep the current version. Pin unreleased work by full commit. Use a patch for a compatible collection of changes and a minor version for substantial interface changes. Document breaking changes and migration steps. Never move an existing tag.

## Release checklist

1. Confirm owner authorization and an unused version. Update `lakefile.toml` and `registry/results.json` together and prepare the release notes. Review downstream compatibility and keep toolchain upgrades separate.
2. Merge through a verified pull request. Confirm that integration also passed on the resulting `main` commit. Run `python3 scripts/check.py release` once on a clean checkout of the exact release commit with no dependency overrides. Check affected consumers when advancing their pins.
3. Record the commit, environment, results and review limits. Tag the verified commit. For this push only, set `FORMAL_RELEASE_TAG` to the authorized tag. Publish the approved notes and verification evidence with the release.
4. Keep access and licensing unchanged unless separately authorized.
