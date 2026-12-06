(** Two free parameters at the axiom line. Under its predicate binder,
    variable 0 is the tested element and variable 2 is the chosen singleton. *)
From Hw Require Syntax Theories Hilbert ProofCode.
Module H := Hw.Syntax.
Definition base := H.Var 0.
Definition predicate := H.Eq (H.Var 0) (H.Var 2).
Definition tag := Theories.HSep base predicate.
Definition law := Theories.separation_formula base predicate.
Definition claim := H.All (H.All law).
Definition axiom_line := Hilbert.ax_certificate tag law.
Definition lines := Hilbert.gen_certificate (Hilbert.gen_certificate axiom_line law) (H.All law).
Lemma literal : law = H.Ex (H.All (H.Iff (Theories.mem (H.Var 0) (H.Var 1))
 (H.And (Theories.mem (H.Var 0) (H.Var 2)) (H.Eq (H.Var 0) (H.Var 3))))).
Proof. reflexivity. Qed.
Theorem accepted (T:Theories.theory) (language:T=Theories.TH \/ T=Theories.THFinite) :
 Theories.axiom_formula T tag = Some law /\ Theories.check_proof T axiom_line law = true /\
 Theories.check_proof T lines claim = true /\
 ProofCode.check_code_for T claim (ProofCode.encode_packet_code (ProofCode.Packet T claim lines))=true.
Proof.
 destruct language as [h|h];subst T;repeat split;try reflexivity;
 rewrite ProofCode.check_code_encode;reflexivity.
Qed.
Print Assumptions accepted.
