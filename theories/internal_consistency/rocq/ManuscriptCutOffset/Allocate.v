(** Eleven finite tables, shared by every hidden action of the rule. *)
From Stdlib Require Import Lists.List.
From ManuscriptCutOffset Require Bank.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveModelTelescope ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticOffsetSubstitutionSetup ArithmeticOffsetScopeOperations ArithmeticRawSubstitutionModelSyntax
 ArithmeticInterchangeCarrier ArithmeticSubstitutionTransportCarrier ArithmeticOffsetShiftProgram ArithmeticShiftEnvelopes
 ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticEquality ArithmeticLogicalDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope.
Local Abbreviation compact:=ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation rn:=rename_term.
Definition requests W:=let C:=Bank.completion W in
 [original (up 0 (Bank.source W));original (up 1 (Bank.images W));
  relative ArithmeticOffsetShiftProgram.program (up 2 (Bank.images W))(Var 0)(Succ(up 2(Bank.images W)));
  original(up 3 C);original(up 4(ArithmeticRawSubstitutionModelSyntax.offsets C));
  relative ArithmeticOffsetShiftProgram.program (up 5(ArithmeticRawSubstitutionModelSyntax.offsets C))(Var 0)
     (Succ(up 5(ArithmeticRawSubstitutionModelSyntax.offsets C)));
  original(up 6(ArithmeticRawSubstitutionModelSyntax.shifts C));original(up 7(ArithmeticRawSubstitutionModelSyntax.scopes C));
  original(up 8(compact C));original(up 9(Bank.scopes W));original(up 10(Bank.shifts W))].
Definition vars i:=Var (10-i).
Lemma source_ren W f:rn f(Bank.source W)=Bank.source(rn f W).
Proof. apply ArithmeticScopeCarrier.scope_limit_rename. Qed.
Lemma images_ren W f:rn f(Bank.images W)=Bank.images(rn f W).
Proof. unfold Bank.images;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename,source_ren;reflexivity. Qed.
Lemma completion_ren W f:rn f(Bank.completion W)=Bank.completion(rn f W).
Proof. unfold Bank.completion;cbn [rename_term];rewrite ArithmeticInterchangeCarrier.limit_rename,ArithmeticOffsetScopeOperations.limit_rename,images_ren;reflexivity. Qed.
Lemma scopes_ren W f:rn f(Bank.scopes W)=Bank.scopes(rn f W).
Proof. unfold Bank.scopes;rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticRawSubstitutionModelSyntax.target_rename,completion_ren;reflexivity. Qed.
Lemma shifts_ren W f:rn f(Bank.shifts W)=Bank.shifts(rn f W).
Proof. unfold Bank.shifts;rewrite ArithmeticShiftEnvelopes.limit_rename,scopes_ren;reflexivity. Qed.
Lemma receiver_ren W f:rn f(Bank.receiver W)=Bank.receiver(rn f W).
Proof. unfold Bank.receiver;rewrite ArithmeticSubstitutionTransportCarrier.limit_rename,shifts_ren;reflexivity. Qed.
Lemma and_ren f A B:rename_formula f(And A B)=And(rename_formula f A)(rename_formula f B).
Proof. reflexivity. Qed.
Local Ltac drop_tables h i:=lazymatch i with O=>idtac|S ?j=>apply and_right in h;drop_tables h j end.
Local Ltac take H i:=
 let h:=fresh "table" in pose proof H as h;unfold requests in h;
 drop_tables h i;apply and_left in h;
 unfold raise in h;rewrite and_ren in h;apply and_right in h;
 first[rewrite original_certificate,model_rename in h|rewrite relative_certificate,relative_model_rename in h];
 cbn [List.length] in h;unfold up,shift_term in h;
 repeat first[rewrite ArithmeticEquality.rename_term_comp in h|rewrite source_ren in h|rewrite images_ren in h|
  rewrite completion_ren in h|rewrite scopes_ren in h|rewrite shifts_ren in h|
  rewrite ArithmeticRawSubstitutionModelSyntax.offsets_rename in h|rewrite ArithmeticRawSubstitutionModelSyntax.shifts_rename in h|
  rewrite ArithmeticRawSubstitutionModelSyntax.scopes_rename in h|rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in h|
  progress cbn [rename_term] in h];exact h.
Lemma from_tables G W Q R (ht:derives G(certificates(requests W))) (dst:derives G(model Q R(Succ Q)))
 (room:derives G(Le(Bank.receiver(up 11 W))Q)):derives G(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance(up 11 W)Q R vars)).
Proof.
 apply Bank.funded;[exact dst|exact room| | | | | | |].
 - take ht 0.
 - take ht 1.
 - take ht 2.
 - take ht 3.
 - apply and_intro;[take ht 4|].
     apply and_intro;[take ht 5|].
     apply and_intro;[take ht 6|].
     apply and_intro;[take ht 7|].
     take ht 8.
 - take ht 9.
 - take ht 10.
Qed.
Theorem with_bank G W Q R Z (dst:derives G(model Q R(Succ Q)))(room:derives G(Le(Bank.receiver W)Q))
 (use:forall J f, (forall F,derives G F->derives J(rename_formula f F))->forall v,
 derives J(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance(rn f W)(rn f Q)(rn f R)v))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply (use_certificates G(requests W)Z).
 refine (use _ (fun i=>11+i) _ vars _).
 - intros F h;apply under;exact(push(requests W) G F h).
 - apply from_tables;[apply here| |].
   + pose proof(push(requests W)G _ dst) as d;unfold raise in d;rewrite model_rename in d;apply under;exact d.
   + pose proof(push(requests W)G _ room) as d;unfold raise in d;cbn [rename_formula] in d;rewrite receiver_ren in d;apply under;exact d.
Qed.
Print Assumptions with_bank.
