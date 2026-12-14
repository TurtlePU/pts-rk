From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine CompactRecords RAMLayout Framing RecordCodec NetBits NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixFile RadixSerial.
Import ListNotations.
Definition U := rank 0.
Definition Pi := node prod_tag.
Definition J := Pi U U.
Definition polymorphic_id := lambda_code (sort_code 0) (Pi (index 0) (index 1))
 (lambda_code (occurrence (index 0)) (index 1) (occurrence (index 0))).
Definition first_entry := next_entry empty_lib polymorphic_id (Pi U (Pi (index 0) (index 1))).
Definition second_entry := next_entry first_entry
 (lambda_code (product_code (sort_code 0) (sort_code 0)) J (occurrence (index 0))) (Pi J J).
Definition nested T := next_entry second_entry (use_code 1 (use_code 0 (sort_code 0))) T.
Definition raw_words f := RecordCodec.encode (RAMLayout.emit 0 (library_node f) []).
Definition encoded_bits c ws := flat_map (digits (NetBits.width c (length ws))) ws.
(** Both earlier declarations are used by reference. One change to a rank in
    the target must flip the verdict on the actual one-head input. *)
Example full_nested_good : decide false 2 (encoded_bits 2 (raw_words (nested J)))=true.
Proof. vm_compute. reflexivity. Qed.
Example full_nested_bad : decide false 2 (encoded_bits 2 (raw_words (nested (Pi U (rank 1)))))=false.
Proof. vm_compute. reflexivity. Qed.
Example tiny_serial : decide false 2 (encoded_bits 2 (raw_words empty_lib))=true.
Proof. vm_compute. reflexivity. Qed.
Example bad_end : decide false 2 (encoded_bits 2 (raw_words empty_lib)++[false])=false.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions full_nested_good.
Print Assumptions full_nested_bad.
Print Assumptions tiny_serial.
Print Assumptions bad_end.
