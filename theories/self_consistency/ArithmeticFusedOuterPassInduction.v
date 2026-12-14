(** One complete greedy sweep agrees with every accepting rank-one worker
    on an actual raw image of the same source term and normal environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticFormulaActions ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRawReplacementProgram ArithmeticFactTransport ArithmeticWorkerBodyZeroSyntax
 ArithmeticParallelPassObservation ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassShapes ArithmeticFusedOuterPassViews
 ArithmeticFusedOuterPassLeaves ArithmeticFusedOuterPassBinder ArithmeticFusedOuterPassApplication.
Module ArithmeticFusedOuterPassInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ready:=ArithmeticFusedOuterPassViews.ready.
Local Abbreviation code:=ArithmeticFusedOuterPassShapes.subject.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Local Ltac eqs e:=repeat first [split|apply eq_reflexivity|exact e|exact tt].
Definition literal G S n E sh a b x v z (m:derives G (ready S)) (ih:derives G (earlier S (code sh a b)))
 (en:derives G (env S n E)) (r:derives G (raw S n E (code sh a b) x)) (w:derives G (worker S n E (code sh a b) v))
 (p:derives G (obs S n x z)):derives G (Eq v z).
Proof.
 destruct sh.
 - eapply (ArithmeticFusedOuterPassLeaves.sort G (checker S) (raw_table S) (pass S));first [field m|eassumption].
 - eapply (ArithmeticFusedOuterPassLeaves.variable G (checker S) (raw_table S) (pass S));first [field m|eassumption].
 - eapply (ArithmeticFusedOuterPassBinder.agree G S false);first [field m|eassumption].
 - eapply (ArithmeticFusedOuterPassBinder.agree G S true);first [field m|eassumption].
 - exact (ArithmeticFusedOuterPassApplication.agree G S n E a b x v z m ih en r w p).
Defined.
Definition step G S t n E x v z (m:derives G (ready S)) (ih:derives G (earlier S t)) (en:derives G (env S n E))
 (r:derives G (raw S n E t x)) (w:derives G (worker S n E t v)) (p:derives G (obs S n x z)):derives G (Eq v z).
Proof.
 eapply (ArithmeticFusedOuterPassShapes.choose G S n E t x _ ltac:(field m) r).
 intros J f move sh a b eq. pose proof (move _ m) as mm;rewrite ArithmeticFusedOuterPassViews.ready_ren in mm.
 pose proof (move _ ih) as ii;rewrite earlier_ren in ii.
 pose proof (move _ en) as ee;unfold env in ee;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in ee.
 pose proof (move _ r) as rr;unfold raw,ArithmeticWorkerBodyZeroSyntax.raw in rr;rewrite ArithmeticRawReplacementProgram.fact_rename in rr.
 pose proof (move _ w) as ww;unfold worker in ww;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in ww.
 pose proof (move _ p) as pp;unfold obs in pp;rewrite ArithmeticParallelPassObservation.obs_rename in pp.
 eapply (literal J (ren f S) (rn f n) (rn f E) sh a b (rn f x) (rn f v) (rn f z));[exact mm| |exact ee| | |exact pp].
 - eapply ArithmeticPrefixRules.restrict;[exact ii|eapply left_equality;[exact eq|apply reflexive]].
 - eapply ArithmeticFactTransport.transport;[|exact rr];eqs eq.
 - eapply ArithmeticFactTransport.transport;[|exact ww];eqs eq.
Defined.
Definition at_code G S t (m:derives G (ready S)) (ih:derives G (earlier S t)):derives G (row S t).
Proof.
 pose proof (push 5 (width S) G _ m) as mm;unfold raise in mm;rewrite ArithmeticFusedOuterPassViews.ready_ren in mm.
 pose proof (push 5 (width S) G _ ih) as ii;unfold raise in ii;rewrite earlier_ren in ii.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply (step _ (lift 5 S) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [do 4 apply under;exact mm|do 4 apply under;exact ii|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all G S (m:derives G (ready S)):derives G (All (property S)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|].
 pose proof (renaming _ _ Datatypes.S m) as mm;rewrite ArithmeticFusedOuterPassViews.ready_ren in mm.
 apply all_intro,imp_intro;eapply at_code;[apply under;exact mm|].
 rewrite <-ArithmeticFusedOuterPassSyntax.past;apply here.
Defined.
Definition agree G K T p n E t x v z (mk:derives G (conditions K))
 (mr:derives G (ArithmeticRawReplacementProgram.model (worker_bound K) (syntax_table K) (Succ (syntax_bound K)) T (Succ (worker_bound K))))
 (mp:derives G (ArithmeticParallelPassObservation.frame p)) (en:derives G (ArithmeticHereditaryNormalSyntax.environment K n E))
 (r:derives G (ArithmeticWorkerBodyZeroSyntax.raw (worker_bound K) T n E t x))
 (w:derives G (ArithmeticTypedEnvironmentSyntax.replaced K (Succ Zero) n E t v)) (o:derives G (ArithmeticParallelPassObservation.obs p n x z)):derives G (Eq v z).
Proof.
 pose (S:=pack K T p).
 assert (m:derives G (ready S)) by (apply and_intro;[exact mk|apply and_intro;[exact mr|exact mp]]).
 pose proof (all_elim G _ t (all G S m)) as h;rewrite inst_property in h.
 eapply (use_row G S t n E x v z);assumption.
Defined.
End ArithmeticFusedOuterPassInduction.
Print Assumptions ArithmeticFusedOuterPassInduction.agree.
