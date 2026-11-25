(** Computed original-PTS witnesses for every standard ordered context operation.
    Arbitrary external graph proofs reconstruct those same literal endpoints.
    No arbitrary-native-witness functionality or native parser is inferred. *)
From Stdlib Require Import Lists.List NArith.NArith NArith.Nnat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping InternalBinary BinaryRealization
 BranchingCarrier ResourceCarrierBridge ResourceContextOperations ResourceContextOperationsNative NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceContextOperationRealization.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module D := ResourceCarrierBridge.ResourceCarrierBridge.
Module B := InternalBinary.InternalBinary.
Module BR := BinaryRealization.BinaryRealization.
Module R := ResourceContextOperations.ResourceContextOperations.
Module N := ResourceContextOperationsNative.ResourceContextOperationsNative.
Module RT := ResourceTyping.ResourceTyping.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Definition NumTerm(i:closed_term) := BR.NumTerm(D.down_at i).
Definition PosTerm(i:closed_term) := BR.PosTerm(D.down_at i).
Definition SuccTerm(i j:closed_term) := BR.SuccTerm(D.down_at i)(D.down_at j).
Definition ContextTerm g := app N.context g.
Definition AppendTerm g d e := app(app(app N.append g)d)e.
Definition BoundTerm g a := app(app N.bound g)a.
Definition OuterTerm g d := app(app N.outer g)d.
Definition ConsTerm(i A g:closed_term) := BC.PairTerm(BC.atom GExtend)(BC.PairTerm(BC.PairTerm i A)g).
Definition TypesConsTerm(A As:closed_term) := BC.PairTerm(BC.atom GExtend)(BC.PairTerm A As).
Lemma natural_witness_typed n : Typed ε(BR.natural_witness n)(NumTerm(BC.quote(encode_nat n))).
Proof.
 eapply tConv;[apply BR.natural_witness_typed| |].
 - unfold NumTerm,BR.NumTerm;rewrite lift_closed_zero;eapply arrow_application;
   [exact B.number_sorted|apply D.down_application,BC.quote_typed].
 - unfold NumTerm,BR.NumTerm;apply beta_app;[reflexivity|symmetry;apply D.down_quote_beta].
Qed.
Lemma positive_witness_typed p : Typed ε(BR.positive_witness p)(PosTerm(BC.quote(encode_positive p))).
Proof.
 eapply tConv;[apply BR.positive_witness_typed| |].
 - unfold PosTerm,BR.PosTerm;rewrite lift_closed_zero;eapply arrow_application;
   [exact B.positive_sorted|apply D.down_application,BC.quote_typed].
 - unfold PosTerm,BR.PosTerm;apply beta_app;[reflexivity|symmetry;apply D.down_quote_beta].
Qed.
Lemma successor_witness_typed n : Typed ε(BR.natural_successor_witness n)
 (SuccTerm(BC.quote(encode_nat n))(BC.quote(encode_nat(S n)))).
Proof.
 eapply tConv;[apply BR.natural_successor_witness_typed| |].
 - unfold SuccTerm,BR.SuccTerm,ResourceRealization.ResourceRealization.Rel;rewrite lift_closed_zero.
   eapply arrow_application;[|apply D.down_application,BC.quote_typed].
   eapply arrow_application;[exact B.successor_sorted|apply D.down_application,BC.quote_typed].
 - unfold SuccTerm,BR.SuccTerm,ResourceRealization.ResourceRealization.Rel.
   apply beta_app;[apply beta_app;[reflexivity|symmetry;apply D.down_quote_beta]|symmetry;apply D.down_quote_beta].
Qed.

Definition context_cons_application i A g hn hg := NB.apply_spine N.context_cons [i;A;g;hn;hg].
Lemma context_cons_application_typed i A g hn hg :
 Typed ε i BC.carrier -> Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε hn (NumTerm i) -> Typed ε hg (ContextTerm g) ->
 Typed ε(context_cons_application i A g hn hg)(ContextTerm(ConsTerm i A g)).
Proof.
 intros Hi HA Hg Hhn Hhg.
 unfold context_cons_application.
 eapply NB.named_spine_application with(fields:=N.context_cons_args)(e:=fun _=>None)
  (F:=N.context_cons_type)(body:=N.Ctx(N.Cons(NVar 0)(NVar 1)(NVar 2))).
 - unfold N.context_cons_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hi|exact HA|exact Hg|exact Hhn|exact Hhg]|]);constructor.
 - exact(NT.close_evaluate(npis N.context_cons_args (N.Ctx(N.Cons(NVar 0)(NVar 1)(NVar 2))))eq_refl).
 - reflexivity.
 - exact N.context_cons_typed.
Qed.

Definition append_nil_application d hd := NB.apply_spine N.append_nil [d;hd].
Lemma append_nil_application_typed d hd :
 Typed ε d BC.carrier -> Typed ε hd (ContextTerm d) ->
 Typed ε(append_nil_application d hd)(AppendTerm(BC.atom GEmpty)d d).
Proof.
 intros Hd Hhd.
 unfold append_nil_application.
 eapply NB.named_spine_application with(fields:=N.append_nil_args)(e:=fun _=>None)
  (F:=N.append_nil_type)(body:=N.App N.Nil(NVar 0)(NVar 0)).
 - unfold N.append_nil_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hd|exact Hhd]|]);constructor.
 - exact(NT.close_evaluate(npis N.append_nil_args (N.App N.Nil(NVar 0)(NVar 0)))eq_refl).
 - reflexivity.
 - exact N.append_nil_typed.
Qed.

Definition append_cons_application i A g d e hn h := NB.apply_spine N.append_cons [i;A;g;d;e;hn;h].
Lemma append_cons_application_typed i A g d e hn h :
 Typed ε i BC.carrier -> Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε d BC.carrier -> Typed ε e BC.carrier -> Typed ε hn (NumTerm i) -> Typed ε h (AppendTerm g d e) ->
 Typed ε(append_cons_application i A g d e hn h)(AppendTerm(ConsTerm i A g)d(ConsTerm i A e)).
Proof.
 intros Hi HA Hg Hd He Hhn Hh.
 unfold append_cons_application.
 eapply NB.named_spine_application with(fields:=N.append_cons_args)(e:=fun _=>None)
  (F:=N.append_cons_type)(body:=N.App(N.Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)(N.Cons(NVar 0)(NVar 1)(NVar 4))).
 - unfold N.append_cons_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hi|exact HA|exact Hg|exact Hd|exact He|exact Hhn|exact Hh]|]);constructor.
 - exact(NT.close_evaluate(npis N.append_cons_args (N.App(N.Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)(N.Cons(NVar 0)(NVar 1)(NVar 4))))eq_refl).
 - reflexivity.
 - exact N.append_cons_typed.
Qed.

Definition bound_zero_application A g a h := NB.apply_spine N.bound_zero [A;g;a;h].
Lemma bound_zero_application_typed A g a h :
 Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε a BC.carrier -> Typed ε h (BoundTerm g a) ->
 Typed ε(bound_zero_application A g a h)(BoundTerm(ConsTerm(BC.atom NZero)A g)(TypesConsTerm A a)).
Proof.
 intros HA Hg Ha Hh.
 unfold bound_zero_application.
 eapply NB.named_spine_application with(fields:=N.bound_zero_args)(e:=fun _=>None)
  (F:=N.bound_zero_type)(body:=N.Bnd(N.Cons N.Zero(NVar 0)(NVar 1))(N.TypeCons(NVar 0)(NVar 2))).
 - unfold N.bound_zero_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact HA|exact Hg|exact Ha|exact Hh]|]);constructor.
 - exact(NT.close_evaluate(npis N.bound_zero_args (N.Bnd(N.Cons N.Zero(NVar 0)(NVar 1))(N.TypeCons(NVar 0)(NVar 2))))eq_refl).
 - reflexivity.
 - exact N.bound_zero_typed.
Qed.

Definition bound_positive_application i A g a hi h := NB.apply_spine N.bound_positive [i;A;g;a;hi;h].
Lemma bound_positive_application_typed i A g a hi h :
 Typed ε i BC.carrier -> Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε a BC.carrier -> Typed ε hi (PosTerm i) -> Typed ε h (BoundTerm g a) ->
 Typed ε(bound_positive_application i A g a hi h)(BoundTerm(ConsTerm i A g)a).
Proof.
 intros Hi HA Hg Ha Hhi Hh.
 unfold bound_positive_application.
 eapply NB.named_spine_application with(fields:=N.bound_positive_args)(e:=fun _=>None)
  (F:=N.bound_positive_type)(body:=N.Bnd(N.Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)).
 - unfold N.bound_positive_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hi|exact HA|exact Hg|exact Ha|exact Hhi|exact Hh]|]);constructor.
 - exact(NT.close_evaluate(npis N.bound_positive_args (N.Bnd(N.Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)))eq_refl).
 - reflexivity.
 - exact N.bound_positive_typed.
Qed.

Definition outer_zero_application A g d h := NB.apply_spine N.outer_zero [A;g;d;h].
Lemma outer_zero_application_typed A g d h :
 Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε d BC.carrier -> Typed ε h (OuterTerm g d) ->
 Typed ε(outer_zero_application A g d h)(OuterTerm(ConsTerm(BC.atom NZero)A g)d).
Proof.
 intros HA Hg Hd Hh.
 unfold outer_zero_application.
 eapply NB.named_spine_application with(fields:=N.outer_zero_args)(e:=fun _=>None)
  (F:=N.outer_zero_type)(body:=N.Out(N.Cons N.Zero(NVar 0)(NVar 1))(NVar 2)).
 - unfold N.outer_zero_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact HA|exact Hg|exact Hd|exact Hh]|]);constructor.
 - exact(NT.close_evaluate(npis N.outer_zero_args (N.Out(N.Cons N.Zero(NVar 0)(NVar 1))(NVar 2)))eq_refl).
 - reflexivity.
 - exact N.outer_zero_typed.
Qed.

Definition outer_successor_application i j A g d hi h := NB.apply_spine N.outer_successor [i;j;A;g;d;hi;h].
Lemma outer_successor_application_typed i j A g d hi h :
 Typed ε i BC.carrier -> Typed ε j BC.carrier -> Typed ε A BC.carrier -> Typed ε g BC.carrier -> Typed ε d BC.carrier -> Typed ε hi (SuccTerm j i) -> Typed ε h (OuterTerm g d) ->
 Typed ε(outer_successor_application i j A g d hi h)(OuterTerm(ConsTerm i A g)(ConsTerm j A d)).
Proof.
 intros Hi Hj HA Hg Hd Hhi Hh.
 unfold outer_successor_application.
 eapply NB.named_spine_application with(fields:=N.outer_successor_args)(e:=fun _=>None)
  (F:=N.outer_successor_type)(body:=N.Out(N.Cons(NVar 0)(NVar 2)(NVar 3))(N.Cons(NVar 1)(NVar 2)(NVar 4))).
 - unfold N.outer_successor_args;repeat(eapply NB.named_spine_cons;[reflexivity|first[exact Hi|exact Hj|exact HA|exact Hg|exact Hd|exact Hhi|exact Hh]|]);constructor.
 - exact(NT.close_evaluate(npis N.outer_successor_args (N.Out(N.Cons(NVar 0)(NVar 2)(NVar 3))(N.Cons(NVar 1)(NVar 2)(NVar 4))))eq_refl).
 - reflexivity.
 - exact N.outer_successor_typed.
Qed.
Fixpoint context_witness(G:RT.context):closed_term :=
 match G with
 |[]=>N.context_nil
 |(i,A)::G=>context_cons_application(BC.quote(encode_nat i))(BC.quote A)(BC.quote(R.encode_context G))
   (BR.natural_witness i)(context_witness G)
 end.
Theorem context_witness_typed G : Typed ε(context_witness G)(ContextTerm(BC.quote(R.encode_context G))).
Proof.
 induction G as[|[i A]G IH];cbn[context_witness R.encode_context R.nil_code R.cons_code R.occurrence RT.rnil RT.rcons BC.quote].
 - exact N.context_nil_typed.
 - apply context_cons_application_typed;auto using BC.quote_typed,natural_witness_typed.
Qed.
Fixpoint append_witness(G D:RT.context):closed_term :=
 match G with
 |[]=>append_nil_application(BC.quote(R.encode_context D))(context_witness D)
 |(i,A)::G=>append_cons_application(BC.quote(encode_nat i))(BC.quote A)
   (BC.quote(R.encode_context G))(BC.quote(R.encode_context D))(BC.quote(R.encode_context(G++D)))
   (BR.natural_witness i)(append_witness G D)
 end.
Theorem append_witness_typed G D : Typed ε(append_witness G D)
 (AppendTerm(BC.quote(R.encode_context G))(BC.quote(R.encode_context D))(BC.quote(R.encode_context(G++D)))).
Proof.
 induction G as[|[i A]G IH];cbn[append_witness R.encode_context R.nil_code R.cons_code R.occurrence RT.rnil RT.rcons BC.quote List.app].
 - apply append_nil_application_typed;auto using BC.quote_typed,context_witness_typed.
 - apply append_cons_application_typed;auto using BC.quote_typed,natural_witness_typed.
Qed.
Definition positive_index_witness n :=
 match N.of_nat(S n) with N0=>B.pos_one|Npos p=>BR.positive_witness p end.
Lemma positive_index_witness_typed n : Typed ε(positive_index_witness n)(PosTerm(BC.quote(encode_nat(S n)))).
Proof.
 unfold positive_index_witness,encode_nat;destruct(N.of_nat(S n))as[|p]eqn:E.
 - pose proof(Nat2N.id(S n));rewrite E in H;discriminate.
 - apply positive_witness_typed.
Qed.
Fixpoint bound_witness(G:RT.context):closed_term :=
 match G with
 |[]=>N.bound_nil
 |(0,A)::G=>bound_zero_application(BC.quote A)(BC.quote(R.encode_context G))(BC.quote(RT.bound G))(bound_witness G)
 |(S i,A)::G=>bound_positive_application(BC.quote(encode_nat(S i)))(BC.quote A)
  (BC.quote(R.encode_context G))(BC.quote(RT.bound G))(positive_index_witness i)(bound_witness G)
 end.
Theorem bound_witness_typed G : Typed ε(bound_witness G)
 (BoundTerm(BC.quote(R.encode_context G))(BC.quote(RT.bound G))).
Proof.
 induction G as[|[i A]G IH];[exact N.bound_nil_typed|].
 destruct i;cbn[bound_witness R.encode_context R.nil_code R.cons_code R.occurrence RT.bound RT.rnil RT.rcons BC.quote].
 - apply bound_zero_application_typed;auto using BC.quote_typed.
 - apply bound_positive_application_typed;auto using BC.quote_typed,positive_index_witness_typed.
Qed.
Fixpoint outer_witness(G:RT.context):closed_term :=
 match G with
 |[]=>N.outer_nil
 |(0,A)::G=>outer_zero_application(BC.quote A)(BC.quote(R.encode_context G))
  (BC.quote(R.encode_context(RT.outer G)))(outer_witness G)
 |(S i,A)::G=>outer_successor_application(BC.quote(encode_nat(S i)))(BC.quote(encode_nat i))(BC.quote A)
  (BC.quote(R.encode_context G))(BC.quote(R.encode_context(RT.outer G)))
  (BR.natural_successor_witness i)(outer_witness G)
 end.
Theorem outer_witness_typed G : Typed ε(outer_witness G)
 (OuterTerm(BC.quote(R.encode_context G))(BC.quote(R.encode_context(RT.outer G)))).
Proof.
 induction G as[|[i A]G IH];[exact N.outer_nil_typed|].
 destruct i;cbn[outer_witness R.encode_context R.nil_code R.cons_code R.occurrence RT.outer RT.rnil RT.rcons BC.quote].
 - apply outer_zero_application_typed;auto using BC.quote_typed.
 - apply outer_successor_application_typed;auto using BC.quote_typed,successor_witness_typed.
Qed.

Theorem all_contexts_realized g : R.ContextForm g->exists h,Typed ε h(ContextTerm(BC.quote g)).
Proof. intro H;destruct(R.context_reconstruction _ H)as[G ->];exists(context_witness G);apply context_witness_typed. Qed.
Theorem all_append_graphs_realized g d e : R.Append g d e->
 exists h,Typed ε h(AppendTerm(BC.quote g)(BC.quote d)(BC.quote e)).
Proof. intro H;destruct(R.append_reconstruction _ _ _ H)as[G[D[->[-> ->]]]];
 exists(append_witness G D);apply append_witness_typed. Qed.
Theorem all_bound_graphs_realized g a : R.Bound g a->
 exists h,Typed ε h(BoundTerm(BC.quote g)(BC.quote a)).
Proof. intro H;destruct(R.bound_reconstruction _ _ H)as[G[-> ->]];
 exists(bound_witness G);apply bound_witness_typed. Qed.
Theorem all_outer_graphs_realized g d : R.Outer g d->
 exists h,Typed ε h(OuterTerm(BC.quote g)(BC.quote d)).
Proof. intro H;destruct(R.outer_reconstruction _ _ H)as[G[-> ->]];
 exists(outer_witness G);apply outer_witness_typed. Qed.

Print Assumptions natural_witness_typed.
Print Assumptions successor_witness_typed.
Print Assumptions context_witness_typed.
Print Assumptions append_witness_typed.
Print Assumptions bound_witness_typed.
Print Assumptions outer_witness_typed.
Print Assumptions all_append_graphs_realized.
Print Assumptions all_bound_graphs_realized.
Print Assumptions all_outer_graphs_realized.
End ResourceContextOperationRealization.
