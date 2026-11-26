(** Open the actual rank of a lambda at its observed context and label.
    Every returned component is a row of the supplied rank table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticRankStampShiftFrame ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyStructural ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCallSyntax ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyLambdaRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Definition term_of(s:fs):=lam(s 2)(s 3). Definition label_of(s:fs):=bind(s 11)(s 10)(s 4)(s 5).
Definition change G bit t u(E:derives G(Eq t u))(H:derives G(shape bit t)):derives G(shape bit u).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 match goal with |-derives (?B::?K) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G t B)end.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply transitivity;[apply symmetry;exact(mv _ E)|apply here].
Defined.
Record view G p n t l (s:fs):=View{
 raw:derives G(Eq t(term_of s));label:derives G(Eq l(label_of s));
 root:derives G(entry p(s 0)n(term_of s)(label_of s)(s 11)(Succ Zero));
 annotation:derives G(entry p(s 0)n(s 2)(s 4)(s 6)(s 8));body:derives G(entry p(s 0)(Succ n)(s 3)(s 5)(s 7)(s 9))
}.
Theorem observe G p d n t l g h X (M:derives G(model_at p))(D:derives G(entry p d n t l g h))(H:derives G(shape true t))
 (go:forall K f s,ext G K f->view K(ren f p)(rn f n)(rn f t)(rn f l)s->derives K(rename_formula f X)):derives G X.
Proof.
 eapply(invert G p d n t l g h X M D);intros K f mv q s bounds ed en et el eg eh tests kids.
 pose proof(mv _ H)as ht;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in ht.
 pose(head:=change _ true _ _ (symmetry _ _ _ et)ht).
 destruct q as [[]|[]|[]];try solve[apply false_elim;eapply imp_elim;[|exact head];eapply ArithmeticFusedOccurrenceCopyStructural.different;discriminate].
 eapply(go K f s mv);constructor;[apply symmetry;exact et|apply symmetry;exact el| | |].
 - pose proof(mv _ D)as r0;unfold entry in r0;rewrite ArithmeticRankedRedexProgram.fact_rename in r0.
   eapply ArithmeticFactTransport.transport;[|exact r0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption].
 - eapply ArithmeticFactTransport.transport;[|exact(fst kids)];repeat first[split|exact tt|apply eq_reflexivity|exact en].
 - eapply ArithmeticFactTransport.transport;[|exact(snd kids)];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact en].
Qed.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Lemma term_ren s f:rn f(term_of s)=term_of(ren f s).
Proof. unfold term_of;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma label_ren s f:rn f(label_of s)=label_of(ren f s).
Proof. unfold label_of,bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Definition lift G p n t l s K f(mv:ext G K f)(V:view G(pars p)n t l s):view K(pars(ren f p))(rn f n)(rn f t)(rn f l)(ren f s).
Proof.
 destruct V as [T L D A B];constructor.
 - pose proof(mv _ T)as e;cbn [rename_formula]in e;rewrite term_ren in e;exact e.
 - pose proof(mv _ L)as e;cbn [rename_formula]in e;rewrite label_ren in e;exact e.
 - pose proof(mv _ D)as e;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren,term_ren,label_ren in e;exact e.
 - pose proof(mv _ A)as e;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in e;exact e.
 - pose proof(mv _ B)as e;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in e;exact e.
Defined.
Theorem uniform G p d n t l g h X (M:derives G(model_at(pars p)))(D:derives G(entry(pars p)d n t l g h))(H:derives G(shape true t))
 (go:forall K f s,ext G K f->view K(pars(ren f p))(rn f n)(rn f t)(rn f l)s->derives K(rename_formula f X)):derives G X.
Proof.
 eapply(observe G(pars p)d n t l g h X M D H);intros K f z mv [et el rt a b];eapply(go K f z mv);constructor;[exact et|exact el| | |].
 all:unfold entry,pars;cbn beta;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact rt|exact a|exact b].
Qed.
End ArithmeticFusedOccurrenceCopyLambdaRows.
Print Assumptions ArithmeticFusedOccurrenceCopyLambdaRows.observe.
