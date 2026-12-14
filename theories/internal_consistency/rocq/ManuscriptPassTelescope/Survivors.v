(** An original variable that survives deletion has a written new lookup
    at its decremented or unchanged index. Both branches use original bump. *)
From ManuscriptPassTelescope Require Export LookupBanks.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticIndexBumpValues
  ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks
  ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticFactTransport ArithmeticShiftCancellation
  ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
From ManuscriptPassPreservation Require VariableContext.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term. Local Abbreviation st := subst_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation bump := ArithmeticIndexBump.bump.
Local Abbreviation ext := (binary GExtend).
Definition map_env (f : term -> term) (e : env) i := f (e i).
Definition point e k C D u i j t y := Imp (bump k j i)
  (Imp (rows e 0 Lookup [C;i;t]) (Imp (rows e 10 Substitute [k;u;t;y]) (rows e 10 Lookup [D;j;y]))).
Definition mapped e k C D u := ArithmeticBoundedQuantifierBlocks.alls 4 (e 10)
  (point (map_env (up 4) e) (up 4 k) (up 4 C) (up 4 D) (up 4 u) (Var 0) (Var 1) (Var 2) (Var 3)).
Lemma point_sub e k C D u i j t y f : subst_formula f (point e k C D u i j t y) =
  point (map_env (st f) e) (st f k) (st f C) (st f D) (st f u) (st f i) (st f j) (st f t) (st f y).
Proof. unfold point,rows; cbn [subst_formula]; rewrite !fact_subst; reflexivity. Qed.
Lemma point_ren e k C D u i j t y f : rename_formula f (point e k C D u i j t y) =
  point (act f e) (rn f k) (rn f C) (rn f D) (rn f u) (rn f i) (rn f j) (rn f t) (rn f y).
Proof. unfold point,rows; cbn [rename_formula]; rewrite !fact_rename; reflexivity. Qed.
Lemma mapped_ren e k C D u f : rename_formula f (mapped e k C D u) =
  mapped (act f e) (rn f k) (rn f C) (rn f D) (rn f u).
Proof. unfold mapped; rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,
  !ArithmeticBoundedClauseSyntax.up_rename; unfold point,rows,act,map_env;
  rewrite !ArithmeticBoundedClauseSyntax.up_rename; reflexivity. Qed.
Lemma small e k C D u : bounded (mapped e k C D u).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded; unfold point; repeat apply bounded_imp;
  first [apply ArithmeticIndexBump.bump_bounded|apply fact_bounded]. Qed.
Lemma lookup_index G W R D i j t (E : derives G (Eq i j))
  (L : derives G (fact R (Succ W) Lookup [D;i;t])) : derives G (fact R (Succ W) Lookup [D;j;t]).
Proof. eapply ArithmeticFactTransport.transport; [|exact L];
  exact (eq_reflexivity _ _, (E,(eq_reflexivity _ _,tt))). Qed.
Lemma lookup_value G W R D i y t (E : derives G (Eq y t))
  (L : derives G (fact R (Succ W) Lookup [D;i;y])) : derives G (fact R (Succ W) Lookup [D;i;t]).
Proof. eapply ArithmeticFactTransport.transport; [|exact L];
  exact (eq_reflexivity _ _,(eq_reflexivity _ _,(E,tt))). Qed.

Theorem use G e k C D u i j t y (M : banks G e) (P : derives G (mapped e k C D u))
  (b : derives G (bump k j i)) (old : derives G (rows e 0 Lookup [C;i;t]))
  (sub : derives G (rows e 10 Substitute [k;u;t;y])) : derives G (rows e 10 Lookup [D;j;y]).
Proof.
  pose (inc := transitive _ _ _ _ (sz _ _ M) (zw _ _ M)).
  pose (ib := transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 old) inc).
  pose (jb := transitive _ _ _ _ (ArithmeticIndexBumpValues.growth G k j i b) ib).
  pose (v := fun idx => nth idx [i;j;t;y] Zero).
  pose proof (ArithmeticUniversalBlocks.assigned 4 G (e 10) _ v
    ltac:(intros [|[|[|[|h]]]] lim; first [exact ib|exact jb|
      exact (Workspace.field _ _ _ _ _ 2 sub)|exact (Workspace.field _ _ _ _ _ 3 sub)|lia]) P) as p.
  rewrite point_sub,!ArithmeticLocalAssignments.assign_up in p.
  unfold point,rows,map_env in p; rewrite !ArithmeticLocalAssignments.assign_up in p.
  exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ p b) old) sub).
Qed.

Definition introduce G e k C D u
  (local : forall J f, ArithmeticSourceModelWitnesses.extends G J f -> forall i j t y,
    derives J (bump (rn f k) j i) -> derives J (rows (act f e) 0 Lookup [rn f C;i;t]) ->
    derives J (rows (act f e) 10 Substitute [rn f k;rn f u;t;y]) ->
    derives J (rows (act f e) 10 Lookup [rn f D;j;y])) : derives G (mapped e k C D u).
Proof.
  apply ArithmeticBoundedQuantifierBlocks.introduce; do 3 apply imp_intro.
  refine (local _ (fun i=>4+i) _ (Var 0) (Var 1) (Var 2) (Var 3) _ _ _).
  - intros A h; do 3 apply under; apply ArithmeticBoundedQuantifierBlocks.push,h.
  - apply under,under,here.
  - apply under,here.
  - apply here.
Defined.

Theorem initial G e D A u (M : banks G e) : derives G (mapped e Zero (ext D A) D u).
Proof.
  apply introduce; intros I f mv i j h y bump0 source output.
  pose (b := move _ _ _ _ mv M). pose (inc := transitive _ _ _ _ (sz _ _ b) (zw _ _ b)).
  rewrite ArithmeticBinaryConstructors.binary_rename in source.
  pose (index := ArithmeticIndexBump.above_value I Zero j i (zero _ _) bump0).
  pose (outer := lookup_index _ _ _ _ _ _ _ index source).
  eapply (VariableContext.tail_type I _ _ _ _ j h _ (model_at b 0 ltac:(simpl;auto)) outer).
  intros J g mg t prev shifted. unfold rows; rewrite fact_rename; cbn [map rename_term].
  pose (next := move _ _ _ _ mg b).
  pose proof (mg _ output) as sub; unfold rows in sub; rewrite fact_rename in sub; cbn [map rename_term] in sub.
  pose (eqt := ArithmeticShiftCancellation.cross_model J _ _ _ _ Zero _ t _ _ (model_at next 0 ltac:(simpl;auto))
    (model_at next 10 ltac:(simpl;tauto)) shifted sub).
  eapply lookup_value; [exact (symmetry _ _ _ eqt)|].
  exact (copy J _ next 0 10 ltac:(simpl;auto) ltac:(simpl;tauto) (mg _ inc) Lookup _ prev).
Qed.
Print Assumptions initial.
