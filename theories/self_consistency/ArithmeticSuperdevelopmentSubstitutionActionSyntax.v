(** Bounded assertion for simultaneous substitution with a varying argument.
    The addition bound permits one more open variable at each strict binder
    child without changing the seed or any of the participating tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionArgumentAction.
Module ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Definition sc (p:nat->term) m t:=fact (p 5) (Succ (p 4)) Scope [m;t].
Definition raw (p:nat->term) k x t a:=fact (p 7) (Succ (p 6)) Substitute [k;x;t;a].
Local Abbreviation arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry.
Local Abbreviation edge:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge.
Definition target (p:nat->term) n t u:=ArithmeticWorkerBodyParallelProgram.pass (p 10) (p 11) n t u.
Definition inputs p m t u n k x y a b:=And (Eq m (Succ n)) (And (Le k n) (And (Le (Add n t) (p 13)) (And (sc p m t)
 (And (arg p n x) (And (arg p n y) (And (edge p n x y) (And (raw p k x t a) (raw p k y u b)))))))).
Definition point p m t u n k x y a b:=Imp (inputs p m t u n k x y a b) (target p n a b).
Definition row p m t u:=alls 6 (p 6) (point (ren (fun i=>6+i) p) (up 6 m) (up 6 t) (up 6 u) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma inputs_rename p m t u n k x y a b f:rename_formula f (inputs p m t u n k x y a b)=
 inputs (ren f p) (rename_term f m) (rename_term f t) (rename_term f u) (rename_term f n) (rename_term f k) (rename_term f x) (rename_term f y) (rename_term f a) (rename_term f b).
Proof. unfold inputs,sc,raw,ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge;cbn [rename_formula];rewrite !fact_rename,!ArithmeticSuperdevelopmentSubstitutionArgument.entry_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma inputs_subst p m t u n k x y a b f:subst_formula f (inputs p m t u n k x y a b)=
 inputs (sub f p) (subst_term f m) (subst_term f t) (subst_term f u) (subst_term f n) (subst_term f k) (subst_term f x) (subst_term f y) (subst_term f a) (subst_term f b).
Proof. unfold inputs,sc,raw,ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge;cbn [subst_formula];rewrite !fact_subst,!ArithmeticSuperdevelopmentSubstitutionArgument.entry_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma point_rename p m t u n k x y a b f:rename_formula f (point p m t u n k x y a b)=
 point (ren f p) (rename_term f m) (rename_term f t) (rename_term f u) (rename_term f n) (rename_term f k) (rename_term f x) (rename_term f y) (rename_term f a) (rename_term f b).
Proof. unfold point,target;cbn [rename_formula];rewrite inputs_rename,ArithmeticWorkerBodyParallelProgram.pass_rename;reflexivity. Qed.
Lemma point_subst p m t u n k x y a b f:subst_formula f (point p m t u n k x y a b)=
 point (sub f p) (subst_term f m) (subst_term f t) (subst_term f u) (subst_term f n) (subst_term f k) (subst_term f x) (subst_term f y) (subst_term f a) (subst_term f b).
Proof. unfold point,target;cbn [subst_formula];rewrite inputs_subst,ArithmeticWorkerBodyParallelProgram.pass_subst;reflexivity. Qed.
Lemma point_ext p q m t u n k x y a b (E:forall i,p i=q i):point p m t u n k x y a b=point q m t u n k x y a b.
Proof. unfold point,inputs,sc,raw,target,ArithmeticSuperdevelopmentSubstitutionArgument.entry,ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge;repeat rewrite E;reflexivity. Qed.
Definition claim:motive.
Proof.
 refine (Motive row _ _ _ _).
 - intros;apply alls_bounded;unfold point,inputs,sc,raw,target,ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge;repeat first [apply bounded_imp|apply bounded_and|apply ArithmeticSuperdevelopmentSubstitutionArgument.entry_bounded|apply fact_bounded|constructor].
 - intros p q m t u E;unfold row;rewrite (E 6);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity.
 - intros;unfold row;rewrite all_block_rename,point_rename,!up_rename;f_equal;apply point_ext;intro i;apply up_rename.
 - intros;unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up.
Defined.
Definition use G p m t u n k x y a b (room:derives G (Le (p 13) (p 6))) (P:derives G (row p m t u)) (H:derives G (inputs p m t u n k x y a b)):derives G (target p n a b).
Proof.
 pose (s:=fun i=>match i with 0=>b|1=>a|2=>y|3=>x|4=>k|_=>n end).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as N.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))))))) as X.
 pose proof (and_left _ _ _ X) as l;pose proof (and_right _ _ _ X) as r.
 assert (HB:forall i,i<6->derives G (Le (s i) (p 6))).
 { intros [|[|[|[|[|[|i]]]]]] hi;try lia.
   1-5: apply reflects;first [exact (field_bound _ (p 7) (Succ (p 6)) Substitute [k;y;u;b] 3 r)|exact (field_bound _ (p 7) (Succ (p 6)) Substitute [k;x;t;a] 3 l)|exact (field_bound _ (p 7) (Succ (p 6)) Substitute [k;y;u;b] 1 r)|exact (field_bound _ (p 7) (Succ (p 6)) Substitute [k;x;t;a] 1 l)|exact (field_bound _ (p 7) (Succ (p 6)) Substitute [k;x;t;a] 0 l)].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact N|exact room]]. }
 pose proof (assigned 6 G (p 6) _ s HB P) as h;rewrite point_subst,!assign_up in h;rewrite (point_ext _ p _ _ _ _ _ _ _ _ _ (fun i=>assign_up 6 s (p i))) in h.
 exact (imp_elim _ _ _ h H).
Defined.
Definition build G p m t u (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall n k x y a b,
 derives K (inputs (ren f p) (rename_term f m) (rename_term f t) (rename_term f u) n k x y a b)->derives K (target (ren f p) n a b)):derives G (row p m t u).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>6+i) (ArithmeticFusedZeroFrameWitnesses.raised 6 (p 6) G _) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));apply here. Defined.
End ArithmeticSuperdevelopmentSubstitutionActionSyntax.
