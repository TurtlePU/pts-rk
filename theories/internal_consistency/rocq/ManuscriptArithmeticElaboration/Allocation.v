(** Allocate all four finite least models from the scheduler digit bound. *)
From ManuscriptArithmeticElaboration Require Export Classifier.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition raw_width:=ArithmeticScopeCarrier.scope_limit.
Definition six_width Q:=NumericFormation.width TypingProgram.ax_sort (raw_width Q).
Lemma six_ren Q f:rn f(six_width Q)=six_width(rn f Q).
Proof. unfold six_width,raw_width;rewrite NumericFormation.width_ren,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition models Q R H S K:=And(model Q R(Succ Q))
 (And (SubjectTags.model(Storage.ceiling Q)H)
 (And (model(raw_width Q) S(Succ(raw_width Q)))
 (TypingProgram.model(six_width Q)S(Succ(raw_width Q))K))).
Lemma models_ren Q R H S K f:rename_formula f(models Q R H S K)=
 models(rn f Q)(rn f R)(rn f H)(rn f S)(rn f K).
Proof. unfold models;cbn [rename_formula];rewrite !model_rename,TagInductionRules.model_ren,TypingViews.model_ren,six_ren.
 unfold raw_width;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma tags G Q Z (use:forall J f H,extends G J f->
 derives J(Le H(OriginalPackets.capacity(Storage.ceiling(rn f Q))))->
 derives J(SubjectTags.model(Storage.ceiling(rn f Q))H)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[apply(SubjectTags.build_table G(Storage.ceiling Q))|].
 match goal with |-derives (?F::?L) _=>apply(use _ Datatypes.S (Var 0)(under_binder G F));
 pose (h:=here L F);rewrite <-TagPackets.ceiling_ren;[exact(and_left _ _ _ h)|exact(and_right _ _ _ h)] end.
Qed.
Lemma graph G Q S Z (use:forall J f K,extends G J f->
 derives J(Le K(OriginalPackets.capacity(six_width(rn f Q))))->
 derives J(TypingProgram.model(six_width(rn f Q))(rn f S)(Succ(raw_width(rn f Q)))K)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[apply(TypingProgram.build G (six_width Q) S (Succ(raw_width Q)))|].
 match goal with |-derives (?F::?L) _=>apply(use _ Datatypes.S (Var 0)(under_binder G F));
 pose (h:=here L F);rewrite <-six_ren;[exact(and_left _ _ _ h)|unfold raw_width;rewrite <-ArithmeticScopeCarrier.scope_limit_rename;exact(and_right _ _ _ h)] end.
Qed.
Lemma compose G J L f h (mf:extends G J f)(mh:extends J L h):extends G L (fun i=>h(f i)).
Proof. intros A p;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mh _ (mf _ p)). Qed.
Definition store Q:=Add (OriginalPackets.capacity Q) (Add (OriginalPackets.capacity(Storage.ceiling Q))
 (Add (OriginalPackets.capacity(raw_width Q)) (OriginalPackets.capacity(six_width Q)))).
Lemma store_ren Q f:rn f (store Q)=store(rn f Q).
Proof. unfold store,OriginalPackets.capacity,ArithmeticFiniteSetActions.capacity;cbn [rn].
 rewrite TagPackets.ceiling_ren, six_ren. unfold raw_width;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma include_right G s t:derives G(Le t(Add s t)).
Proof. eapply ArithmeticOrderDeductions.right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma store_bounds G Q:derives G(And(Le (OriginalPackets.capacity Q)(store Q))
 (And(Le (OriginalPackets.capacity(Storage.ceiling Q))(store Q))
 (And(Le (OriginalPackets.capacity(raw_width Q))(store Q))(Le (OriginalPackets.capacity(six_width Q))(store Q))))).
Proof. unfold store;repeat apply and_intro;repeat first [apply ArithmeticAdditionCancellation.extend_right|
 apply include_right|eapply transitive;[|apply include_right]].
Qed.
Theorem allocate G Q Z (use:forall J f R H S K,extends G J f->
 derives J(models(rn f Q) R H S K)->
 derives J(Le R(store(rn f Q)))->derives J(Le H(store(rn f Q)))->
 derives J(Le S(store(rn f Q)))->derives J(Le K(store(rn f Q)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(OriginalPackets.at_model G Q);intros J f R mf rb src.
 eapply(tags J (rn f Q));intros L h H mh hb tagger.
 eapply(OriginalPackets.at_model L (raw_width(rn h(rn f Q))));intros F a S ma sb raw.
 unfold raw_width in raw;rewrite ArithmeticScopeCarrier.scope_limit_rename in raw.
 eapply(graph F (rn a(rn h(rn f Q))) S);intros B b K mb kb six.
 assert (reindex:rn(fun i=>b(a(h(f i))))Q=rn b(rn a(rn h(rn f Q)))) by (rewrite !rename_term_comp;reflexivity).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp. apply(use _ _ (rn b(rn a(rn h R)))(rn b(rn a H))(rn b S) K
 (compose _ _ _ _ _ (compose _ _ _ _ _ (compose _ _ _ _ _ mf mh) ma) mb)).

 all:rewrite reindex.
 2-5:pose (cap:=store_bounds B (rn b(rn a(rn h(rn f Q))))).
 2:{ eapply transitive;[exact(mb _ (ma _ (mh _ rb)))|exact(and_left _ _ _ cap)]. }
 2:{ eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ cap))].
   pose proof(ma _ hb)as z;change(derives F(Le(rn a H)(OriginalPackets.capacity(rn a(Storage.ceiling(rn h(rn f Q))))))) in z.
   rewrite TagPackets.ceiling_ren in z. pose proof(mb _ z)as z';change(derives B(Le(rn b(rn a H))(OriginalPackets.capacity(rn b(Storage.ceiling(rn a(rn h(rn f Q)))))))) in z'.
   rewrite TagPackets.ceiling_ren in z';exact z'. }
 2:{ eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cap)))].
   unfold raw_width in sb|-*. rewrite ArithmeticScopeCarrier.scope_limit_rename in sb.
   pose proof(mb _ sb)as z;change(derives B(Le(rn b S)(OriginalPackets.capacity(rn b(ArithmeticScopeCarrier.scope_limit(rn a(rn h(rn f Q)))))))) in z.
   rewrite ArithmeticScopeCarrier.scope_limit_rename in z;exact z. }
 2:{ eapply transitive;[exact kb|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cap)))]. }
 unfold models. apply and_intro;[|apply and_intro;[|apply and_intro]].
 - moved mh src r; moved ma r r'; moved mb r' r'';exact r''.
 - pose proof(ma _ tagger) as z;rewrite TagInductionRules.model_ren in z. pose proof(mb _ z)as q;rewrite TagInductionRules.model_ren in q;exact q.
 - moved mb raw r. unfold raw_width;rewrite <-ArithmeticScopeCarrier.scope_limit_rename;exact r.
 - exact six.
Qed.
Print Assumptions allocate.
