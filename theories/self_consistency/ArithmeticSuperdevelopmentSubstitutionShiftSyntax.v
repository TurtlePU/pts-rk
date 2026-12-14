(** The bounded shift action on one superdevelopment edge in any open scope.
    Both output shift facts bound their own witnesses in the induction row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSuperdevelopmentSubstitutionShiftSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Definition sc (p:nat->term) n t:=fact (p 5) (Succ (p 4)) Scope [n;t].
Definition slide (p:nat->term) k t u:=fact (p 7) (Succ (p 6)) Shift [k;t;u].
Definition target (p:nat->term) n t u:=ArithmeticWorkerBodyParallelProgram.pass (p 10) (p 11) n t u.
Definition point p n t u k x y:=Imp (sc p n t) (Imp (Le k n) (Imp (slide p k t x) (Imp (slide p k u y) (target p (Succ n) x y)))).
Definition row p n t u:=alls 3 (p 6) (point (ren (fun i=>3+i) p) (up 3 n) (up 3 t) (up 3 u) (Var 2) (Var 1) (Var 0)).
Lemma point_rename p n t u k x y f:rename_formula f (point p n t u k x y)=point (ren f p) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f k) (rename_term f x) (rename_term f y).
Proof. unfold point,sc,slide,target;cbn [rename_formula];rewrite !fact_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma point_subst p n t u k x y f:subst_formula f (point p n t u k x y)=point (sub f p) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f k) (subst_term f x) (subst_term f y).
Proof. unfold point,sc,slide,target;cbn [subst_formula];rewrite !fact_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma point_ext p q n t u k x y (E:forall i,p i=q i):point p n t u k x y=point q n t u k x y.
Proof. unfold point,sc,slide,target;rewrite (E 4),(E 5),(E 6),(E 7),(E 10),(E 11);reflexivity. Qed.
Definition claim:motive.
Proof.
 refine (Motive row _ _ _ _).
 - intros;apply alls_bounded;unfold point;repeat first [apply bounded_imp|apply fact_bounded|constructor].
 - intros p q n t u E;unfold row;rewrite (E 6);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity.
 - intros;unfold row;rewrite all_block_rename,point_rename,!up_rename;f_equal;apply point_ext;intro i;apply up_rename.
 - intros;unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up.
Defined.
Definition use G p n t u k x y (P:derives G (row p n t u)) (S0:derives G (sc p n t)) (K:derives G (Le k n)) (A:derives G (slide p k t x)) (B:derives G (slide p k u y)):derives G (target p (Succ n) x y).
Proof.
 pose (s:=fun i=>match i with 0=>y|1=>x|_=>k end).
 assert (H:forall i,i<3->derives G (Le (s i) (p 6))).
 { intros [|[|[|i]]] hi;try lia;apply reflects;[exact (field_bound _ (p 7) (Succ (p 6)) Shift [k;u;y] 2 B)|exact (field_bound _ (p 7) (Succ (p 6)) Shift [k;t;x] 2 A)|exact (field_bound _ (p 7) (Succ (p 6)) Shift [k;t;x] 0 A)]. }
 pose proof (assigned 3 G (p 6) _ s H P) as h;rewrite point_subst,!assign_up in h;rewrite (point_ext _ p _ _ _ _ _ _ (fun i=>assign_up 3 s (p i))) in h.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h S0) K) A) B).
Defined.
Definition build G p n t u (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k x y,
 derives K (sc (ren f p) (rename_term f n) (rename_term f t))->derives K (Le k (rename_term f n))->
 derives K (slide (ren f p) k (rename_term f t) x)->derives K (slide (ren f p) k (rename_term f u) y)->
 derives K (target (ren f p) (Succ (rename_term f n)) x y)):derives G (row p n t u).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 4 apply imp_intro.
 eapply (go _ (fun i=>3+i));[intros Z h;do 4 apply under;exact (push 3 (p 6) G _ h)|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
End ArithmeticSuperdevelopmentSubstitutionShiftSyntax.
