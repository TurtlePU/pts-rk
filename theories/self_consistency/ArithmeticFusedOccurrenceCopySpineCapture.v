(** An EA witness for one captured application, its signed source,
    original declaration and joined physical copy at a named address.
    The address and all term/label fields fit the rooted position chart;
    the two classifiers fit the original signed chart. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticOffsetContextData
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticStampCopyProgram ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopySpineLocation ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box. Local Abbreviation pos:=ArithmeticFusedOccurrenceCopySpineLocation.at_node. Local Abbreviation raw:=ArithmeticCheckerFacts.fact.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Definition width(e:fs):=Add(e 10)(e 17).
(** Coordinates are address, old function/argument/type/mark, current
    function/argument/function mark/argument mark/result grade, and the
    product classifier of the original terminal variable. *)
Definition point(e s:fs):=
 let t:=app(s 1)(s 2) in let u:=app(s 5)(s 6) in let a:=tag(s 9)(s 7)(s 8) in
 And(pos e(s 0)t(s 4)u a)(And(raw(e 0)(Succ(e 17))Context[e 1;e 2;t;s 3;s 4])
 (And(cp(box e)(e 3)(e 4)(e 5)t(s 4)u a)(And(picked(box e)(e 3)(s 1))(And(Le(Succ(e 3))(e 1))
 (And(raw(e 19)(Succ(e 18))Lookup[e 2;e 3;s 10])(And(Eq(s 5)(e 4))(Eq(s 7)(e 5)))))))).
Definition found e:=exists_block 11(width e)(point(rr(fun i=>11+i)e)Var).
Lemma point_ext e z s v(E:forall i,e i=z i)(F:forall i,i<11->s i=v i):point e s=point z v.
Proof. unfold point;rewrite(ArithmeticFusedOccurrenceCopySpineLocation.at_ext _ _ _ _ _ _ _ E).
 unfold picked;rewrite(ArithmeticOccurrenceRouteAlternatives.branch_ext _ true(box e)(box z)_ _ _ _ _ (fun i=>E(6+i))).
 unfold cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,box;repeat rewrite E;repeat rewrite F by lia;reflexivity. Qed.
Lemma point_ren e s f:rename_formula f(point e s)=point(rr f e)(rr f s).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineLocation.at_ren,ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticFusedOccurrenceCopyChoice.picked_ren,!ArithmeticCheckerFacts.fact_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticFusedOccurrenceCopySpineLocate.tag_ren;reflexivity. Qed.
Lemma point_sub e s f:subst_formula f(point e s)=point(ss f e)(ss f s).
Proof. unfold point,cp,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel,picked;cbn[subst_formula];rewrite ArithmeticFusedOccurrenceCopySpineLocation.at_sub,ArithmeticStampCopyProgram.copied_subst,ArithmeticOccurrenceRouteAlternatives.branch_sub,!ArithmeticCheckerFacts.fact_subst,!ArithmeticOffsetContextData.binary_subst.
 unfold tag;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma found_ext e z(E:forall i,e i=z i):found e=found z.
Proof. unfold found,width;rewrite(E 10),(E 17);f_equal;apply point_ext;[intro i;unfold rr;rewrite E;reflexivity|reflexivity]. Qed.
Lemma found_ren e f:rename_formula f(found e)=found(rr f e).
Proof. unfold found;rewrite block_rename,point_ren;f_equal;apply point_ext;[intro i;apply up_rename|intros i I;unfold rr;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact I]. Qed.
Lemma found_sub e f:subst_formula f(found e)=found(ss f e).
Proof. unfold found;rewrite block_subst,point_sub;f_equal;apply point_ext;[intro i;apply lifted_up|intros i I;unfold ss;cbn [subst_term];apply lifts_before;exact I]. Qed.
Lemma found_bounded e:bounded(found e).
Proof. apply exists_bounded;unfold point,cp;repeat first[apply ArithmeticFusedOccurrenceCopySpineLocation.at_bounded|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_le|apply bounded_and]. Qed.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive(fun e _ _ _ _ _ _=>found e)
 (fun e _ _ _ _ _ _=>found_bounded e)(fun e z _ _ _ _ _ _=>found_ext e z)(fun e _ _ _ _ _ _=>found_ren e)(fun e _ _ _ _ _ _=>found_sub e).
Definition store G e s(room:forall i,i<11->derives G(Le(s i)(width e)))(site:derives G(point e s)):derives G(found e).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 11(width e)_ s);[exact room|rewrite point_sub,(point_ext (ss(assign 11 s)(rr(fun i=>11+i)e))e(ss(assign 11 s)Var)s (fun i=>assign_up 11 s(e i))(fun i I=>assign_before 11 s i I));exact site]. Defined.
Theorem open_site G e B(H:derives G(found e))(go:forall K f s,ext G K f->derives K(point(rr f e)s)->derives K(rename_formula f B)):derives G B.
Proof. eapply eliminate;[|exact H];unfold raise;eapply(go _ (fun i=>11+i)Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
End ArithmeticFusedOccurrenceCopySpineCapture.
Print Assumptions ArithmeticFusedOccurrenceCopySpineCapture.store.
