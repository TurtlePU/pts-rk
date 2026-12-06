(** Reconstruct finite PTSe derivation DATA from arbitrary accepted raw
    proof trees. Acceptance only supplies Boolean equations: there is no
    elimination of an existential Prop proof into a certificate and no
    search for an original typing derivation. *)
From Stdlib Require Import Bool.Bool Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ProofBinaryCodec
  ExplicitBinaryProofs ExplicitCertificateCompiler.

Module ExplicitProofReconstruction.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitProofChecker.ExplicitProofChecker.

Definition derivation (j : judgment) : Type :=
  match j with
  | ContextJudgment G => wf G
  | TypingJudgment G t A => typ G t A
  | EqualityJudgment G t u A => equal G t u A
  end.
Fixpoint premise_data (js : list judgment) : Type :=
  match js with nil => unit | List.cons j js => (derivation j * premise_data js)%type end.

Definition build_rule (r : instance) : premise_data (premises r) -> derivation (conclusion r).
Proof.
  destruct r; cbn [premises conclusion premise_data derivation]; intro H;
    repeat match goal with H : (_ * _)%type |- _ => destruct H end.
  - exact wf_empty.
  - eapply wf_extend; eassumption.
  - apply typ_sort; assumption.
  - apply typ_variable; assumption.
  - eapply typ_product; eassumption.
  - eapply typ_lambda; eassumption.
  - eapply typ_application; eassumption.
  - eapply typ_conversion; eassumption.
  - apply equal_reflexive; assumption.
  - apply equal_symmetric; assumption.
  - eapply equal_transitive; eassumption.
  - eapply equal_beta; eassumption.
  - eapply equal_product; eassumption.
  - eapply equal_lambda; eassumption.
  - eapply equal_application; eassumption.
  - eapply equal_conversion; eassumption.
Defined.

Definition raw_derivation c := sigT (fun j : judgment =>
  ((encode_judgment j = c) * derivation j)%type).

Definition recover_claim c j (d : raw_derivation c) (E : c = encode_judgment j) : derivation j.
Proof.
  destruct d as [k [EK HK]].
  assert (F : k = j) by (apply judgment_injective; exact (eq_trans EK E)).
  destruct F; exact HK.
Defined.

Fixpoint recover_children (rec : code -> bool)
  (get : forall c, rec c = true -> raw_derivation (claim c))
  (js : list judgment) (ps : list code) : check_children rec js ps = true -> premise_data js.
Proof.
  destruct js as [|j js], ps as [|p ps]; cbn [check_children]; intro H;
    try discriminate; [exact tt|].
  apply andb_true_iff in H as [H HT]; apply andb_true_iff in H as [HC HP].
  apply code_eqb_true in HC; split.
  - exact (recover_claim (claim p) j (get p HP) HC).
  - exact (recover_children rec get js ps HT).
Defined.

Fixpoint recover_tree fuel (c : code) : check_tree fuel c = true -> raw_derivation (claim c).
Proof.
  destruct fuel as [|fuel], c as [tag|j [tag|r ps]]; intro H; try discriminate.
  cbn [check_tree] in H.
  destruct (decode_instance r) as [ri|] eqn:ER; [|discriminate].
  destruct (decode_list ps) as [children|] eqn:EP; [|discriminate].
  apply andb_true_iff in H as [E HC]; apply code_eqb_true in E.
  exists (conclusion ri); split; [symmetry; exact E|].
  apply build_rule; exact (recover_children (check_tree fuel) (recover_tree fuel) (premises ri) children HC).
Defined.

Definition recover c (H : check c = true) : raw_derivation (claim c) :=
  recover_tree (code_size c) c H.

Definition translate_accepted c (H : check c = true) n (G : Ctx nat n) t A
  (E : claim c = encode_judgment (TypingJudgment G t A)) :=
  ExplicitCertificateCompiler.compile (recover_claim (claim c) (TypingJudgment G t A) (recover c H) E).

Theorem translation_checked c H n G t A E :
  NativeProofCodes.NativeProofCodes.check G (translate_accepted c H n G t A E) = true /\
  NativeProofCodes.NativeProofCodes.matches (translate_accepted c H n G t A E) t A.
Proof. apply ExplicitCertificateCompiler.compiled_checked. Qed.

Definition translate_number p c n (G : Ctx nat n) t A
  (HD : ProofBinaryCodec.decode p = Some c) (H : ExplicitBinaryProofs.proof_check p = true)
  (E : claim c = encode_judgment (TypingJudgment G t A)) : NativeProofCodes.NativeProofCodes.Certificate n.
Proof.
  refine (translate_accepted c _ n G t A E).
  unfold ExplicitBinaryProofs.proof_check in H; rewrite HD in H; exact H.
Defined.
Theorem numerical_translation_checked p c n G t A HD H E :
  NativeProofCodes.NativeProofCodes.check G (translate_number p c n G t A HD H E) = true /\
  NativeProofCodes.NativeProofCodes.matches (translate_number p c n G t A HD H E) t A.
Proof. apply translation_checked. Qed.

End ExplicitProofReconstruction.
Print Assumptions ExplicitProofReconstruction.recover.
Print Assumptions ExplicitProofReconstruction.translation_checked.
Print Assumptions ExplicitProofReconstruction.numerical_translation_checked.
