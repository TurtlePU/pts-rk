(** Standard coverage for the literal annotated original source operation.
    The witness is executable on original Term; both lambda annotations and
    bodies are traversed. Arbitrary accepted raw outputs are recovered by the
    independently proved raw_rename/Context.wr agreement. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier CodeSubstitution
  ResourceSourceLift ResourceSourceLiftBinaryRealization ResourceSourceLiftIndexRealization
  ResourceAnalysisShift NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceSourceLiftRealization.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
  ResourceSourceLiftBinaryRealization.ResourceSourceLiftBinaryRealization
  ResourceSourceLift.ResourceSourceLift.
Definition At(k t u:closed_term) := app(app(app lifting k)t)u.
Definition UnaryTerm t(x:closed_term) := PairTerm(atom t)x.
Definition BinaryTerm t(x y:closed_term) := UnaryTerm t(PairTerm x y).
Definition sort_application k r h := NamedBeta.NamedBeta.apply_spine sort[k;r;h].
Lemma sort_application_typed k r h : Typed ε k carrier -> Typed ε r carrier ->
  Typed ε h(NumTerm r) -> Typed ε(sort_application k r h)(At k(UnaryTerm TSort r)(UnaryTerm TSort r)).
Proof.
 intros Hk Hr Hh;unfold sort_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=sort_args)(e:=fun _=>None)
   (F:=sort_type)(body:=Lift(NVar 10)(Unary TSort(NVar 11))(Unary TSort(NVar 11))).
 - unfold sort_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hr|exact Hh]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate
     (npis sort_args(Lift(NVar 10)(Unary TSort(NVar 11))(Unary TSort(NVar 11))))eq_refl).
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Lift Unary BranchingCarrier.BranchingCarrier.Node].
   try rewrite !lift_closed_zero;reflexivity.
 - exact sort_typed.
Qed.
Definition variable_application k i j h := NamedBeta.NamedBeta.apply_spine variable[k;i;j;h].
Lemma variable_application_typed k i j h : Typed ε k carrier -> Typed ε i carrier -> Typed ε j carrier ->
  Typed ε h(ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.At k i j) ->
  Typed ε(variable_application k i j h)(At k(UnaryTerm TVar i)(UnaryTerm TVar j)).
Proof.
 intros Hk Hi Hj Hh;unfold variable_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=var_args)(e:=fun _=>None)
   (F:=var_type)(body:=Lift(NVar 10)(Unary TVar(NVar 11))(Unary TVar(NVar 12))).
 - unfold var_args;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hi|exact Hj|exact Hh]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate
     (npis var_args(Lift(NVar 10)(Unary TVar(NVar 11))(Unary TVar(NVar 12))))eq_refl).
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Lift Unary BranchingCarrier.BranchingCarrier.Node].
   try rewrite !lift_closed_zero;reflexivity.
 - exact variable_typed.
Qed.
Definition binder_application b k kp A Ap B Bp hk hA hB :=
  NamedBeta.NamedBeta.apply_spine(binder b)[k;kp;A;Ap;B;Bp;hk;hA;hB].
Lemma binder_application_typed b k kp A Ap B Bp hk hA hB :
  Typed ε k carrier -> Typed ε kp carrier -> Typed ε A carrier -> Typed ε Ap carrier ->
  Typed ε B carrier -> Typed ε Bp carrier -> Typed ε hk(SuccTerm k kp) ->
  Typed ε hA(At k A Ap) -> Typed ε hB(At kp B Bp) ->
  Typed ε(binder_application b k kp A Ap B Bp hk hA hB)
    (At k(BinaryTerm(if b then TPi else TLam)A B)(BinaryTerm(if b then TPi else TLam)Ap Bp)).
Proof.
 intros Hk Hkp HA HAp HB HBp Hhk HhA HhB;unfold binder_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=binder_args)(e:=fun _=>None)
   (F:=binder_type b)(body:=Lift(NVar 10)(Binary(if b then TPi else TLam)(NVar 12)(NVar 14))
     (Binary(if b then TPi else TLam)(NVar 13)(NVar 15))).
 - unfold binder_args,binder_codes,binder_edge;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hkp|exact HA|exact HAp|exact HB|exact HBp|exact Hhk|exact HhA|exact HhB]|]);constructor.
 - destruct b;apply NamedTemplates.NamedTemplates.close_evaluate.
 - destruct b;cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Lift Unary Binary BranchingCarrier.BranchingCarrier.Node];
   try rewrite !lift_closed_zero;reflexivity.
 - exact(binder_typed b).
Qed.
Definition app_application k f fp u up hf hu :=
  NamedBeta.NamedBeta.apply_spine application[k;f;fp;u;up;hf;hu].
Lemma app_application_typed k f fp u up hf hu : Typed ε k carrier ->
  Typed ε f carrier -> Typed ε fp carrier -> Typed ε u carrier -> Typed ε up carrier ->
  Typed ε hf(At k f fp) -> Typed ε hu(At k u up) ->
  Typed ε(app_application k f fp u up hf hu)(At k(BinaryTerm TApp f u)(BinaryTerm TApp fp up)).
Proof.
 intros Hk Hf Hfp Hu Hup Hhf Hhu;unfold app_application.
 eapply NamedBeta.NamedBeta.named_spine_application with(fields:=app_args)(e:=fun _=>None)
   (F:=app_type)(body:=Lift(NVar 10)(Binary TApp(NVar 11)(NVar 13))(Binary TApp(NVar 12)(NVar 14))).
 - unfold app_args,app_codes;repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
     [reflexivity|first[exact Hk|exact Hf|exact Hfp|exact Hu|exact Hup|exact Hhf|exact Hhu]|]);constructor.
 - exact(NamedTemplates.NamedTemplates.close_evaluate
     (npis app_args(Lift(NVar 10)(Binary TApp(NVar 11)(NVar 13))(Binary TApp(NVar 12)(NVar 14))))eq_refl).
 - cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update napps Lift Unary Binary BranchingCarrier.BranchingCarrier.Node].
   try rewrite !lift_closed_zero;reflexivity.
 - exact application_typed.
Qed.

Fixpoint shifted_code {n}(k:nat)(M:Term nat n):code := match M with
 |𝓤 r=>sort_code r
 |var i=>var_code(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(fin_number i))
 |Π A B=>pi_code(shifted_code k A)(shifted_code(S k)B)
 |lam A b=>lam_code(shifted_code k A)(shifted_code(S k)b)
 |app f u=>app_code(shifted_code k f)(shifted_code k u)
 end.
Fixpoint witness {n}(k:nat)(M:Term nat n):closed_term := match M with
 |𝓤 r=>sort_application(quote(encode_nat k))(quote(encode_nat r))(natural_witness r)
 |var i=>variable_application(quote(encode_nat k))(quote(encode_nat(fin_number i)))
   (quote(encode_nat(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k(fin_number i))))
   (ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness k(fin_number i))
 |Π A B=>binder_application true(quote(encode_nat k))(quote(encode_nat(S k)))
   (quote(encode_term A))(quote(shifted_code k A))(quote(encode_term B))(quote(shifted_code(S k)B))
   (natural_successor_witness k)(witness k A)(witness(S k)B)
 |lam A b=>binder_application false(quote(encode_nat k))(quote(encode_nat(S k)))
   (quote(encode_term A))(quote(shifted_code k A))(quote(encode_term b))(quote(shifted_code(S k)b))
   (natural_successor_witness k)(witness k A)(witness(S k)b)
 |app f u=>app_application(quote(encode_nat k))(quote(encode_term f))(quote(shifted_code k f))
   (quote(encode_term u))(quote(shifted_code k u))(witness k f)(witness k u)
 end.
Theorem witness_typed {n}(M:Term nat n) k : Typed ε(witness k M)
  (At(quote(encode_nat k))(quote(encode_term M))(quote(shifted_code k M))).
Proof.
 revert k;induction M;intro k;cbn[witness shifted_code encode_term sort_code var_code pi_code lam_code app_code quote].
 - apply sort_application_typed;auto using quote_typed,natural_witness_typed.
 - apply(binder_application_typed true);auto using quote_typed,natural_successor_witness_typed.
 - apply variable_application_typed;auto using quote_typed,ResourceSourceLiftIndexRealization.ResourceSourceLiftIndexRealization.witness_typed.
 - apply(binder_application_typed false);auto using quote_typed,natural_successor_witness_typed.
 - apply app_application_typed;auto using quote_typed.
Qed.
Lemma raw_shifted_code_at {n}(M:Term nat n) : forall k rho,
  (forall i,rho i=ResourceAnalysisShift.ResourceAnalysisShift.shift_index k i) ->
  raw_rename rho(encode_term M)=Some(shifted_code k M).
Proof.
 induction M;intros k rho Hr;cbn[encode_term raw_rename shifted_code].
 - rewrite nat_roundtrip;reflexivity.
 - rewrite(IHM1 k rho Hr);cbn[bind].
   rewrite(IHM2(S k)(lift_renaming rho));[reflexivity|].
   intros[|i];cbn[lift_renaming ResourceAnalysisShift.ResourceAnalysisShift.shift_index];[reflexivity|now rewrite Hr].
 - rewrite nat_roundtrip;cbn[bind];rewrite Hr;reflexivity.
 - rewrite(IHM1 k rho Hr);cbn[bind].
   rewrite(IHM2(S k)(lift_renaming rho));[reflexivity|].
   intros[|i];cbn[lift_renaming ResourceAnalysisShift.ResourceAnalysisShift.shift_index];[reflexivity|now rewrite Hr].
 - rewrite(IHM1 k rho Hr);cbn[bind];rewrite(IHM2 k rho Hr);reflexivity.
Qed.
Theorem raw_shifted_code {n}(M:Term nat n) k :
  raw_rename(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k)(encode_term M)=Some(shifted_code k M).
Proof. apply raw_shifted_code_at;reflexivity. Qed.
Theorem shifted_code_exact k n(M:Term nat(k+n)) : shifted_code k M=
  encode_term(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n M).
Proof.
 pose proof(raw_shifted_code M k)as H.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.raw_cutoff_shift_encode in H.
 now injection H as <-.
Qed.
Theorem standard_typed k n(M:Term nat(k+n)) : Typed ε(witness k M)
  (At(quote(encode_nat k))(quote(encode_term M))
    (quote(encode_term(ResourceAnalysisShift.ResourceAnalysisShift.shift_term k n M)))).
Proof. rewrite <-shifted_code_exact;apply witness_typed. Qed.
Theorem raw_coverage k n source target : Scoped(k+n)source ->
  raw_rename(ResourceAnalysisShift.ResourceAnalysisShift.shift_index k)source=Some target ->
  exists h,Typed ε h(At(quote(encode_nat k))(quote source)(quote target)).
Proof.
 intros Hs Hr;destruct(ResourceAnalysisShift.ResourceAnalysisShift.raw_shift_source k n source target Hs Hr)
   as[M[-> ->]]. exists(witness k M);apply standard_typed.
Qed.
End ResourceSourceLiftRealization.
Print Assumptions ResourceSourceLiftRealization.witness_typed.
Print Assumptions ResourceSourceLiftRealization.raw_shifted_code.
Print Assumptions ResourceSourceLiftRealization.standard_typed.
Print Assumptions ResourceSourceLiftRealization.raw_coverage.
