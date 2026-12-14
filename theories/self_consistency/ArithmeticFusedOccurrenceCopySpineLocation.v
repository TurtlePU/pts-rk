(** A demand on the innermost captured application may inspect its single
    physical address. The address advances in the old and current terms
    and both stamp trees together. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseAssignments ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyRooted
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineLocation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pos:=ArithmeticFusedOccurrenceCopyPositionTrack.tracked. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition at_node(e:fs)b t l u a:=pos(e 11)(e 10)(e 12)(e 13)(e 14)(e 15)b(e 3)t l u a.
Definition target R e u:=Or(inert(e 16)u)(test R e Zero Zero Zero Zero Zero Zero).
Definition point R e b t l u a:=Imp(at_node e b t l u a)(target R e u).
Definition line R(e:fs)t l u a:=ArithmeticBoundedQuantifierBlocks.alls 1(e 10)(point R(rr S e)(Var 0)(up 1 t)(up 1 l)(up 1 u)(up 1 a)).
Definition action R e(_ t _:term)l u a:=line R e t l u a.
Lemma at_ext e z b t l u a(E:forall i,e i=z i):at_node e b t l u a=at_node z b t l u a.
Proof. unfold at_node;repeat rewrite E;reflexivity. Qed.
Lemma at_ren e b t l u a g:rename_formula g(at_node e b t l u a)=at_node(rr g e)(rn g b)(rn g t)(rn g l)(rn g u)(rn g a).
Proof. unfold at_node,pos,ArithmeticFusedOccurrenceCopyPosition.addressed,ArithmeticFusedOccurrenceCopyAddress.span;cbn [rename_formula];rewrite ArithmeticFusedOccurrenceCopyPosition.at_ren,ArithmeticFusedOccurrenceCopyRooted.size_ren;reflexivity. Qed.
Lemma at_sub e b t l u a g:subst_formula g(at_node e b t l u a)=at_node(ss g e)(st g b)(st g t)(st g l)(st g u)(st g a).
Proof. unfold at_node,pos,ArithmeticFusedOccurrenceCopyPosition.addressed,ArithmeticFusedOccurrenceCopyAddress.span;cbn [subst_formula];rewrite ArithmeticFusedOccurrenceCopyPosition.at_sub,ArithmeticFusedOccurrenceCopyRooted.size_sub;reflexivity. Qed.
Lemma point_ext R e z b t l u a(E:forall i,e i=z i):point R e b t l u a=point R z b t l u a.
Proof. unfold point,target;rewrite(at_ext _ _ _ _ _ _ _ E),E,(ArithmeticRankedOccurrenceInduction.test_ext R e z _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren R e b t l u a g:rename_formula g(point R e b t l u a)=point R(rr g e)(rn g b)(rn g t)(rn g l)(rn g u)(rn g a).
Proof. unfold point,target;cbn[rename_formula];rewrite at_ren,ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub R e b t l u a g:subst_formula g(point R e b t l u a)=point R(ss g e)(st g b)(st g t)(st g l)(st g u)(st g a).
Proof. unfold point,target;cbn[subst_formula];rewrite at_sub,ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma line_ext R e z t l u a(E:forall i,e i=z i):line R e t l u a=line R z t l u a.
Proof. unfold line;rewrite E;f_equal;apply point_ext;intro i;unfold rr;rewrite E;reflexivity. Qed.
Lemma line_ren R e t l u a g:rename_formula g(line R e t l u a)=line R(rr g e)(rn g t)(rn g l)(rn g u)(rn g a).
Proof. unfold line;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma line_sub R e t l u a g:subst_formula g(line R e t l u a)=line R(ss g e)(st g t)(st g l)(st g u)(st g a).
Proof. unfold line;rewrite block_subst,point_sub,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma at_bounded e b t l u a:bounded(at_node e b t l u a).
Proof. unfold at_node,pos,ArithmeticFusedOccurrenceCopyPosition.addressed;repeat first[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and|apply bounded_le]. Qed.
Definition motive R:=ArithmeticRankedOccurrenceInduction.Motive(action R)
 (fun p d n t l g h=>ltac:(apply alls_bounded;unfold point,target;apply bounded_imp;[apply at_bounded|apply bounded_or;[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]]))
 (fun p q d n t l g h E=>line_ext R p q n l g h E)(fun p d n t l g h f=>line_ren R p n l g h f)(fun p d n t l g h f=>line_sub R p n l g h f).
Definition read G R e b t l u a(H:derives G(line R e t l u a))(B:derives G(Le b(e 10)))(P:derives G(at_node e b t l u a)):derives G(target R e u).
Proof. pose(s:=fun _:nat=>b);pose proof(assigned 1 G(e 10)_ s ltac:(intros;exact B)H)as d.
 rewrite point_sub,!assign_up,(point_ext R _ e _ _ _ _ _ (fun j=>assign_up 1 s(e j)))in d;exact(imp_elim _ _ _ d P). Defined.
Definition introduce G R e t l u a(go:forall K g b,ext G K g->derives K(Le b(rn g(e 10)))->derives K(at_node(rr g e)b(rn g t)(rn g l)(rn g u)(rn g a))->derives K(target R(rr g e)(rn g u))):derives G(line R e t l u a).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(e 10)H)end.
 eapply(go _ S(Var 0)m);[apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here]. Defined.
End ArithmeticFusedOccurrenceCopySpineLocation.
Print Assumptions ArithmeticFusedOccurrenceCopySpineLocation.read.
