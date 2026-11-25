# Additive load-path recovery — prepared, unsealed

The original fresh build passed. The original kernel stage exited1 before proof replay because parent -Q theories PTSrk overwrote the child Interpretation_of_R mapping. Its command, log, result and retrieved observation remain unchanged and hash-bound. The runner itself is sealed and unchanged.

This separate runner uses exactly the same600-second full recursive VM command with only the same -Q groups reordered parent-first. It writes kernel-corrected.* and never overwrites original kernel.*. Original snapshot authorization, runner/baseline/Git/source/registration/discovery gates are checked before and after replay. Existing .vo hashes are additionally compared before/after. No rebuild, proof-source edit, checker flag removal or accepted result is presumed.

Root review and launch sequence:

    python3 _build/resource-native-20261105/kernel-recovery/seal-recovery.py --root-recovery-confirmed
    python3 _build/resource-native-20261105/kernel-recovery/run-kernel.py --root-recovery-authorized

Keep the second command attached and retrieve its completed tool result, then:

    python3 _build/resource-native-20261105/kernel-recovery/retrieve-kernel.py
    python3 _build/resource-native-20261105/kernel-recovery/final-recovery.py
    python3 _build/resource-native-20261105/audit-runner/archive.py

The final checker retains every original gate; final-delta.diff shows only additive recovery verification, no-overwrite protection and kernel-stage mapping to kernel-corrected. The normalized stages.kernel entry retains its actual stage=kernel-corrected. Assumption inventory comes from that full replay and must equal the fresh pristine inventory exactly. The failed kernel result is separately retained in final.json. The unchanged original archive script copies every failed/corrected stage file and recovery reference; the reference binds this separate durable runner seal. No recovery is launched by preparation or review.
