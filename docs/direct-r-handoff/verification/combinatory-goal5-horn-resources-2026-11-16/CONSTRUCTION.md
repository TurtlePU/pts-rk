# Readback tables and Horn resource bounds

**Step 2 remains open.** Three new modules preserve the prior proof development.

`NormalizedReadbackHornBounds.readback_bound` covers all local readback instances using an input reduction profile, literal rank, scope and supplied script size. Every intermediate is an actual reduct or subterm; the supplied script is charged.

`NormalizedHornProgramBounds.instance_facts` bounds all ground-rule facts from the instance code budget F, including shifted lookup and the newly constructed substitution. This holds even for invalid candidates. `table_code_bound` and `saturation_work` bound the literal emitted table and the existing saturation worker, using the exhaustive finite universe. They do not charge candidate enumeration or validation.

`NormalizedReadbackTableResources.accepted` prunes ignored weak-script payloads, preserving the actual readback result. Its budget is `128*(R+n+(8*M)^(3^H)+M+1)^2`; it needs no supplied-script-size premise. If R, n, H and M are below `tower(h,seed)` and seed >= 128, table serialization plus saturation work and the field budget are at most `tower(h+192,seed+64)`.

These bounds are native arithmetic theorems. The all-typing-field original-L bound, full candidate construction costs, bounded coded confluence/lifting, all-producer composition and actual EA deductions are still required. No source/checker rule, original PTS judgment, A/C/J or note/PDF was changed.
