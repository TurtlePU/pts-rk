(** Track a single retained declaration through later binders. The three
    simultaneous weakenings start at the declaration's original observed
    substitution, so their number can be symbolic. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticCapturedBinderRows ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticFusedSymbolicLowerOffset ArithmeticFusedSymbolicOffsetRead ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticSelectedDeclarationTransport ArithmeticTypedSourcePackets
 ArithmeticTermTowerBounds ArithmeticFixedOriginOperations ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftExtension ArithmeticOffsetShiftCoherence ArithmeticTypingOffsetCarrier
 ArithmeticFusedSymbolicFreshClassifier ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFactTransport.
Module ArithmeticFusedSymbolicDeclarationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.shifted. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation dpth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let hh:=constr:(and_right _ _ _ h) in field hh].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
(* n0, j0, operand, declaration, raw result, script, normal result. *)
Definition basis F (p:nat->term):=And (Le (p 1)(p 0))(And (sc F (p 0)(p 2))
 (And (sc F (Succ(p 0))(p 3))(row(src F)(p 0)(p 1)(p 2)(p 3)(p 4)(p 5)(p 6)))).
Definition place F p d n j u T V:=And (basis F p)(And (dpth(p 0)d n)(And (dpth(p 1)d j)
 (And (off F Zero d (p 2)u)(And (off F Zero d (p 3)T)(off F Zero d (p 6)V))))).
Lemma basis_ren F p f:rename_formula f(basis F p)=basis (rename_parameters f F)(ren f p).
Proof. unfold basis;cbn [rename_formula];rewrite !ArithmeticTypingOffsetOrigin.type_scope_rename,ArithmeticCapturedBinderRows.row_ren;reflexivity. Qed.
Lemma basis_sub F p f:subst_formula f(basis F p)=basis (subst_parameters f F)(sub f p).
Proof. unfold basis,sc,row,ArithmeticTypedSourcePackets.read,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma place_ren F p d n j u T V f:rename_formula f(place F p d n j u T V)=place (rename_parameters f F)(ren f p)(rn f d)(rn f n)(rn f j)(rn f u)(rn f T)(rn f V).
Proof. unfold place,dpth;cbn [rename_formula];rewrite basis_ren,!ArithmeticTypingOffsetOrigin.offset_rename;reflexivity. Qed.
Lemma place_sub F p d n j u T V f:subst_formula f(place F p d n j u T V)=place (subst_parameters f F)(sub f p)(subst_term f d)(subst_term f n)
 (subst_term f j)(subst_term f u)(subst_term f T)(subst_term f V).
Proof. unfold place,dpth;cbn [subst_formula];rewrite basis_sub,!ArithmeticTypingOffsetOrigin.offset_subst;reflexivity. Qed.
Lemma bounded_place F p d n j u T V:bounded(place F p d n j u T V).
Proof. unfold place,basis,dpth,sc,row,ArithmeticTypedSourcePackets.read,off,ArithmeticOffsetSubstitutionSyntax.offset;repeat first [apply bounded_and|
 apply ArithmeticOffsetShiftProgram.fact_bounded|apply ArithmeticNormalizedFacts.fact_bounded|apply fact_bounded|constructor]. Qed.
Lemma place_ext F p q d n j u T V (e:forall i,i<7->p i=q i):place F p d n j u T V=place F q d n j u T V.
Proof. unfold place,basis;rewrite (e 0),(e 1),(e 2),(e 3),(e 4),(e 5),(e 6) by lia;reflexivity. Qed.
Definition scoped G F p (m:derives G(conditions F))(b:derives G(basis F p)):derives G(sc F (p 0)(p 6)).
Proof. eapply (scope_input_fact G F Scope _ m);eapply (ArithmeticTypingOffsetCarrier.readback_scope G true F);[exact m|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ b))))]. Qed.
Definition initial G F p (m:derives G(conditions F))(b:derives G(basis F p)):derives G(place F p Zero(p 0)(p 1)(p 2)(p 3)(p 6)).
Proof. apply and_intro;[exact b|apply and_intro;[apply arithmetic,addition_zero|apply and_intro;[apply arithmetic,addition_zero|]]].
 apply and_intro;[apply (ArithmeticFixedOriginOperations.zero_offset G F (p 0));[exact m|field b]|apply and_intro].
 - apply (ArithmeticFixedOriginOperations.zero_offset G F (Succ(p 0)));[exact m|field b].
 - exact (ArithmeticFixedOriginOperations.zero_offset G F (p 0)(p 6)m(scoped G F p m b)).
Qed.
Definition read G F p d n j u T V x h z (m:derives G(conditions F))(cap:derives G(Le d(amount F)))
 (loc:derives G(place F p d n j u T V))(actual:derives G(row(dst F)n j u T x h z)):derives G(Eq V z).
Proof. pose(b:=and_left _ _ _ loc). pose(ne:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ loc))).
 pose(je:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))).
 eapply (ArithmeticFusedSymbolicOffsetRead.compare G F(p 0)(p 1)Zero d(p 2)(p 3)(p 4)(p 5)(p 6)u T V x h z);
 [exact m|apply zero|field b|exact cap|field b|field b|field b|field loc|field loc|field loc|].
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ actual)| |exact (and_right _ _ _ actual)];eqs.
Qed.
Definition extend G F p d n j u T V u1 T1 X (m:derives G(conditions F))(cap:derives G(Le(Succ d)(amount F)))
 (loc:derives G(place F p d n j u T V))(us:derives G(sh F Zero u u1))(ts:derives G(sh F Zero T T1))
 (go:forall J f V1,mv G J f->derives J(sh (rename_parameters f F)Zero(rn f V)V1)->
 derives J(place (rename_parameters f F)(ren f p)(Succ(rn f d))(Succ(rn f n))(Succ(rn f j))(rn f u1)(rn f T1)V1)->derives J(rename_formula f X)):derives G X.
Proof.
 pose (ms:=substitution_conditions _ _ m). pose (d1:=transitive _ _ _ _ cap (amount_input_bound _ _ m)). pose (b:=and_left _ _ _ loc). pose (sv:=scoped G F p m b).
 assert (ou:derives G(off F Zero(Succ d)(p 2)u1)).
 { eapply (ArithmeticOffsetShiftExtension.advance G (substitutions F)(p 0)Zero d(p 2)u u1);[exact ms|exact d1|apply zero|field b|field loc|exact us]. }
 assert (ot:derives G(off F Zero(Succ d)(p 3)T1)).
 { eapply (ArithmeticOffsetShiftExtension.advance G (substitutions F)(Succ(p 0))Zero d(p 3)T T1);[exact ms|exact d1|apply zero|field b|field loc|exact ts]. }
 eapply ArithmeticFusedSymbolicLowerOffset.choose;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G(substitutions F)(p 0)Zero(Succ d)(p 6)ms d1 (zero _ _)sv)|].
 intros J f V1 move ov. pose(F1:=rename_parameters f F). pose proof(move _ loc) as old;rewrite place_ren in old. pose proof(move _ m) as mm;rewrite conditions_rename in mm.
 apply (go J f V1 move);[eapply (ArithmeticOffsetShiftCoherence.adjacent J (ArithmeticOffsetSubstitutionSetup.coherence(substitutions F1))Zero(rn f d)(rn f(p 6))(rn f V)V1);
 [exact (coherence_conditions _ _ mm)|field old|exact ov]|].
 apply and_intro;[field old|apply and_intro;[eapply ArithmeticFusedSymbolicVariableDepth.lift;[field old|apply eq_reflexivity|apply eq_reflexivity]|apply and_intro]].
 - eapply ArithmeticFusedSymbolicVariableDepth.lift;[field old|apply eq_reflexivity|apply eq_reflexivity].
 - pose proof(move _ ou) as su;rewrite ArithmeticTypingOffsetOrigin.offset_rename in su. pose proof(move _ ot) as st;rewrite ArithmeticTypingOffsetOrigin.offset_rename in st.
   apply and_intro;[exact su|apply and_intro;[exact st|exact ov]].
Qed.
End ArithmeticFusedSymbolicDeclarationOrigin.
Print Assumptions ArithmeticFusedSymbolicDeclarationOrigin.extend.
Print Assumptions ArithmeticFusedSymbolicDeclarationOrigin.read.
