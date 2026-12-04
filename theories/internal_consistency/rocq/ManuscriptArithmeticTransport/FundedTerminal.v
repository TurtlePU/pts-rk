(** Charge the written equality and the recursive typing proof to the same
    physical conversion node. A single bounded induction carries an observation
    from a universe classifier to the erasure of the final classifier. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFormulaActions
 ArithmeticBoundedDigits ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticFactTransport.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction StoppedHead ProbeLookup.
From ManuscriptArithmeticTyping Require ErasureFunction TerminalCases.
From ManuscriptArithmeticTransport Require Import TraceActions PhysicalBudget MarkerStates.
From ManuscriptArithmeticTransport Require EqualityTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition row V H F M c:=ArithmeticBoundedQuantifierBlocks.alls 4 V
 (Imp (typed (up 4 V) (up 4 H) (Var 3) probe_types HeadFacts.probe_grades (up 4 c) (Var 2) (Var 1) Zero)
 (Imp (stopped (up 4 V) (up 4 H) (Var 2))
 (Imp (fact (up 4 H) (Succ (up 4 V)) Code [Var 3;Var 1;Var 0])
 (Imp (Le (up 4 c) (up 4 M)) (state (up 4 F) (up 4 c) (Var 0)))))).
Definition property V H F M:=row (sh V) (sh H) (sh F) (sh M) (Var 0).
Definition prior V H F M c:=ArithmeticInductionSyntax.before (property V H F M) c.
Lemma row_ren V H F M c f:rename_formula f (row V H F M c)=row (rn f V)(rn f H)(rn f F)(rn f M)(rn f c).
Proof. unfold row,typed;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite !fact_rename,stop_ren,state_ren;
 cbn [map rn];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma row_sub V H F M c f:subst_formula f (row V H F M c)=
 row (subst_term f V)(subst_term f H)(subst_term f F)(subst_term f M)(subst_term f c).
Proof. unfold row,typed;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite !fact_subst,stop_sub,state_sub;
 cbn [map subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma at_term V H F M c:inst c (property V H F M)=row V H F M c.
Proof. unfold inst,property;rewrite row_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma prop_ren V H F M f:rename_formula (lift_rename f)(property V H F M)=property (rn f V)(rn f H)(rn f F)(rn f M).
Proof. unfold property;rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren V H F M c f:rename_formula f(prior V H F M c)=prior (rn f V)(rn f H)(rn f F)(rn f M)(rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma small V H F M c:bounded(row V H F M c).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;repeat apply bounded_imp;
 first [apply fact_bounded|apply StoppedHead.small|apply ArithmeticBoundedDigits.digit_bounded|constructor]. Qed.
Lemma read G V H F M c n t T z (I:derives G(row V H F M c)) (T0:derives G(typed V H n probe_types HeadFacts.probe_grades c t T Zero))
 (N:derives G(stopped V H t)) (A:derives G(fact H (Succ V) Code [n;T;z])) (room:derives G(Le c M)):
 derives G(state F c z).
Proof.
 pose (a:=fun i=>nth i [z;T;t;n] Zero).
 assert (B:forall i,i<4->derives G(Le (a i) V)).
 { intros [|[|[|[|i]]]] l;try lia;eapply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 2 A)|exact (field_bound _ _ _ _ _ 1 A)|
   exact (field_bound _ _ _ _ _ 4 T0)|exact (field_bound _ _ _ _ _ 0 A)]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 G _ _ a B I) as P;unfold typed in P;cbn [subst_formula] in P;
 rewrite !fact_subst,stop_sub,state_sub in P;cbn [map subst_term] in P;rewrite !ArithmeticLocalAssignments.assign_up in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P T0) N) A) room).
Qed.
Lemma step G W V R H F M n c t T z (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (growth:derives G(monotonic F M))
 (sorts:derives G(seeds V F)) (beta:derives G(EqualityTransport.steps V H F M))
 (past:derives G(prior V H F M c)) (type:derives G(typed V H n probe_types HeadFacts.probe_grades c t T Zero))
 (stop:derives G(stopped V H t)) (erase:derives G(fact H (Succ V) Code [n;T;z])) (room:derives G(Le c M)):
 derives G(state F c z).
Proof.
 eapply (TerminalCases.inspect _ _ _ _ _ _ _ _ _ _ model raw type stop).
 - intros J f i mv same;rewrite state_ren.
   pose proof (mv _ model) as m;rewrite TypingViews.model_ren in m.
   pose proof (mv _ sorts) as seeds0;rewrite seeds_ren in seeds0.
   pose proof (mv _ erase) as er;rewrite fact_rename in er.
   eapply grow;[rewrite <-mono_ren;apply mv,growth|apply ArithmeticOrderDeductions.zero|exact (mv _ room)|].
   eapply sort_state;[exact m|exact seeds0|].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f n;rn f T;rn f z]);[|exact er].
   split;[apply eq_reflexivity|split;[apply symmetry;exact same|split;[apply eq_reflexivity|exact tt]]].
 - intros J f p e A B x y mv target root child left right eq;rewrite state_ren.
   pose proof (mv _ model) as m;rewrite TypingViews.model_ren in m.
   pose proof (mv _ raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
   pose proof (mv _ beta) as b;rewrite EqualityTransport.steps_ren in b.
   pose proof (mv _ growth) as g;rewrite mono_ren in g.
   pose proof (mv _ past) as prior0;rewrite prior_ren in prior0.
   pose proof (mv _ stop) as ready;rewrite stop_ren in ready.
   pose proof (mv _ erase) as er;rewrite fact_rename in er.
   assert (same:derives J(Eq y (rn f z))).
   { eapply ErasureFunction.unique;[exact m|exact r|exact right|].
     eapply (ArithmeticFactTransport.transport _ _ _ _ [rn f n;rn f T;rn f z]);[|exact er].
     split;[apply eq_reflexivity|split;[apply symmetry;exact target|split;[apply eq_reflexivity|exact tt]]]. }
   pose proof (ArithmeticOrderDeductions.right_equality _ _ _ _ root (PhysicalBudget.conversion J A B p e)) as mass.
   pose proof (ArithmeticCallBounds.forget_successor _ _ _ mass) as sum.
   pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ sum (mv _ room)) as avail.
   destruct (PhysicalBudget.two _ _ _ _ mass) as [lt _].
   pose proof (ArithmeticPrefixRules.use_row _ _ _ _ prior0 lt) as ih;rewrite at_term in ih.
   assert (old:derives J(state (rn f F) p x)).
   { eapply read;[exact ih|exact child|exact ready|exact left|].
     eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|exact avail]. }
   pose proof (EqualityTransport.transfer _ _ _ _ _ _ _ _ _ _ _ m g b eq) as cross.
   eapply change_subject;[exact same|]. eapply grow;[exact g|exact sum|exact (mv _ room)|].
   exact (TraceActions.run _ _ _ _ _ _ _ false cross avail old).
Qed.
Lemma advance G W V R H F M c (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (growth:derives G(monotonic F M))
 (sorts:derives G(seeds V F)) (beta:derives G(EqualityTransport.steps V H F M))
 (past:derives G(prior V H F M c)):derives G(row V H F M c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ model) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite TypingViews.model_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ raw) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ growth) as g;unfold ArithmeticQuantifierBlocks.raise in g;rewrite mono_ren in g.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ sorts) as s;unfold ArithmeticQuantifierBlocks.raise in s;rewrite seeds_ren in s.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ beta) as b;unfold ArithmeticQuantifierBlocks.raise in b;rewrite EqualityTransport.steps_ren in b.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 V _ _ past) as p;unfold ArithmeticQuantifierBlocks.raise in p;rewrite prior_ren in p.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply step;[do 4 apply under;exact m|do 4 apply under;exact r|do 4 apply under;exact g|do 4 apply under;exact s|
 do 4 apply under;exact b|do 4 apply under;exact p|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem all_proofs G W V R H F M (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (growth:derives G(monotonic F M))
 (sorts:derives G(seeds V F)) (beta:derives G(EqualityTransport.steps V H F M)):
 derives G(All (property V H F M)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply small|].
 pose proof (renaming _ _ S model) as m;rewrite TypingViews.model_ren in m.
 pose proof (renaming _ _ S raw) as r;rewrite ArithmeticCheckerFacts.model_rename in r.
 pose proof (renaming _ _ S growth) as g;rewrite mono_ren in g.
 pose proof (renaming _ _ S sorts) as s;rewrite seeds_ren in s.
 pose proof (renaming _ _ S beta) as b;rewrite EqualityTransport.steps_ren in b.
 apply all_intro,imp_intro;eapply advance;[apply under;exact m|apply under;exact r|apply under;exact g|apply under;exact s|apply under;exact b|].
 unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;apply here.
Qed.
Theorem terminal G W V R H F M n c t T z (model:derives G(TypingProgram.model V R (Succ W) H))
 (raw:derives G(ArithmeticCheckerFacts.model W R (Succ W))) (growth:derives G(monotonic F M))
 (sorts:derives G(seeds V F)) (beta:derives G(EqualityTransport.steps V H F M))
 (type:derives G(typed V H n probe_types probe_grades c t T Zero)) (stop:derives G(stopped V H t))
 (erase:derives G(fact H (Succ V) Code [n;T;z])) (room:derives G(Le c M)):
 derives G(state F c z).
Proof.
 pose proof (all_elim _ _ c (all_proofs _ _ _ _ _ _ _ model raw growth sorts beta)) as A.
 rewrite at_term in A;eapply read;eassumption.
Qed.
Print Assumptions all_proofs.
Print Assumptions terminal.
