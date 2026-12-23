# Cryptographic Timestamp Proof — paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter (v2)`
- **Proof Package Generated:** `2026-12-23 15:30:43 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f9f99650182c0beda67b855c3e0a0ffc915c019066ceff9818ca263009e8854c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:30:42 UTC** (signed by DigiCert, serial `0x6EA1EE6A9D94B5FE9BB8D69C879C52DF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf` | 636,549 | `4f5a047010b32b5cce455c345043d79fc246387da00f9d00567f5fa8d8c80c19` |
| `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_source.zip` | 25,600 | `845ef111293ed00b08f5d7c99816de9138866c43c02219c9a24d85ca94b329a6` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f9f99650182c0beda67b855c3e0a0ffc915c019066ceff9818ca263009e8854c`) at **`2026-12-23 15:30:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf.tsr` certifies `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf` (SHA-256 `4f5a047010b32b5cce455c345043d79fc246387da00f9d00567f5fa8d8c80c19`) at **`2026-12-23 15:30:42 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f9f99650182c0beda67b855c3e0a0ffc915c019066ceff9818ca263009e8854c`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf.ots` certifies `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf` (SHA-256 `4f5a047010b32b5cce455c345043d79fc246387da00f9d00567f5fa8d8c80c19`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25570608
- **GitHub:** https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25570608`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter/tree/v2`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_profinite-rigidity-nec-nonorientable-hyperbolic-coxeter (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf` and `profinite_rigidity_nec_nonorientable_hyperbolic_coxeter_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
