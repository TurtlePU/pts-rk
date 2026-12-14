(** Splicing a sorted declaration out of the source telescope. The three
    alternatives express lookup above, at, and below the substitution index. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticSourceModelWitnesses
 ArithmeticFactTransport ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable ArithmeticModelCarrier ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticOperationLeaves ArithmeticNormalHistoryTraversal ArithmeticLookupConstructors ArithmeticShiftConstructors.
Module ArithmeticSortedLookupMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticUniversalBlocks.ArithmeticUniversalBlocks.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation num B R a i:=(fact R (Succ B) Natural [a;i]).
Local Abbreviation look B R E i c:=(fact R (Succ B) Lookup [E;i;srt c]).
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition rows B R W T C E d V i c :=
 And (Imp (Le (Succ i) d) (Imp (look B R C i c) (look W T E i c)))
 (And (Imp (look B R C d c) (Eq V (srt c)))
 (Imp (Le d i) (Imp (look B R C (Succ i) c) (look W T E i c)))).
Definition point B R W T C E d V i c cv:=Imp (num B R c cv) (rows B R W T C E d V i c).
Definition mapped B R W T C E d V:=alls 3 B (point (up 3 B)(up 3 R)(up 3 W)(up 3 T)(up 3 C)(up 3 E)(up 3 d)(up 3 V)(Var 2)(Var 1)(Var 0)).
Lemma rows_ren B R W T C E d V i c f:rename_formula f (rows B R W T C E d V i c)=rows (rn f B)(rn f R)(rn f W)(rn f T)(rn f C)(rn f E)(rn f d)(rn f V)(rn f i)(rn f c).
Proof. unfold rows;cbn [rename_formula];rewrite !fact_rename;cbn [map];rewrite !ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_ren B R W T C E d V i c cv f:rename_formula f (point B R W T C E d V i c cv)=point (rn f B)(rn f R)(rn f W)(rn f T)(rn f C)(rn f E)(rn f d)(rn f V)(rn f i)(rn f c)(rn f cv).
Proof. unfold point;cbn [rename_formula];rewrite fact_rename,rows_ren;reflexivity. Qed.
Lemma mapped_ren B R W T C E d V f:rename_formula f (mapped B R W T C E d V)=mapped (rn f B)(rn f R)(rn f W)(rn f T)(rn f C)(rn f E)(rn f d)(rn f V).
Proof. unfold mapped;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma point_sub B R W T C E d V i c cv f:subst_formula f (point B R W T C E d V i c cv)=point (subst_term f B)(subst_term f R)(subst_term f W)(subst_term f T)(subst_term f C)(subst_term f E)(subst_term f d)(subst_term f V)(subst_term f i)(subst_term f c)(subst_term f cv).
Proof. unfold point,rows;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma mapped_bounded B R W T C E d V:bounded (mapped B R W T C E d V).
Proof. apply alls_bounded;unfold point,rows;repeat first [apply fact_bounded|apply bounded_imp|apply bounded_and|constructor]. Qed.
Definition at_index G B R W T C E d V i c cv (H:derives G (mapped B R W T C E d V)) (I:derives G (Le i B)) (N:derives G (num B R c cv)):
 derives G (rows B R W T C E d V i c).
Proof.
 pose (f:=fun z:nat=>match z with 0=>cv|1=>c|_=>i end).
 assert (bound:forall z,z<3->derives G (Le (f z) B)).
 { intros [|[|[|z]]] hz;try lia;[apply reflects;exact (field_bound _ _ _ Natural [c;cv] 1 N)|apply reflects;exact (field_bound _ _ _ Natural [c;cv] 0 N)|exact I]. }
 pose proof (assigned 3 G B _ f bound H) as p;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in p;exact (imp_elim _ _ _ p N).
Qed.
Definition pack G B R W T C E d V
 (every:forall J f i c cv,ext G J f->derives J (num (rn f B)(rn f R)c cv)->
 derives J (rows (rn f B)(rn f R)(rn f W)(rn f T)(rn f C)(rn f E)(rn f d)(rn f V) i c)):
 derives G (mapped B R W T C E d V).
Proof.
 unfold mapped,point;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 exact (every _ (fun i=>3+i)(Var 2)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 3 G B _) (here _ _)).
Qed.
Definition zero_value G B R C A c (M:derives G (model B R (Succ B))) (L:derives G (look B R (exd C A) Zero c)):derives G (Eq A (srt c)).
Proof. eapply ArithmeticSelectedCodomainLeaves.sort_input;[exact M|eapply ArithmeticSelectedVariableClassifier.zero_shift;[exact M|exact L]]. Qed.
Theorem initial G B R W T D A (M:derives G (model B R (Succ B))) (Q:derives G (model W T (Succ W))) (I:derives G (Le B W)):
 derives G (mapped B R W T (exd D A) D Zero A).
Proof.
 apply pack;intros J f i c cv m N;rewrite ArithmeticBinaryConstructors.binary_rename;cbn [rename_term].
 pose proof (m _ M) as mm;rewrite model_rename in mm;pose proof (m _ Q) as mq;rewrite model_rename in mq.
 unfold rows;apply and_intro;[apply imp_intro,false_elim;eapply imp_elim;[apply (successor_impossible _ i)|eapply transitive;[apply here|apply zero]]|apply and_intro].
 - apply imp_intro;eapply zero_value;[apply under;exact mm|apply here].
 - apply imp_intro,imp_intro;eapply ArithmeticModelCarrier.original_fact;[apply under,under;exact (m _ I)|apply under,under;exact mm|apply under,under;exact mq|eapply ArithmeticOuterCodomainVariable.lookup_sort;[apply under,under;exact mm|apply here]].
Qed.
End ArithmeticSortedLookupMap.
Print Assumptions ArithmeticSortedLookupMap.initial.
