(** Carry a real beta contraction across deletion of an arbitrary variable.
    The substituted annotation and the raised replacement come directly
    from the substitution on the lambda in the source redex. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTermTowerBounds ArithmeticEquality
  ArithmeticFormulaActions ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticScopeCarrier
  ArithmeticSubstitutionScope ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticClauseFormula.
From ManuscriptPassOutputs Require DeletedApplication.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptErasureSubstitute Require FullNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticEquality.ArithmeticEquality EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation raw W R:=(model W R (Succ W)). Local Abbreviation row W R:=(fact R (Succ W)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation red:=SignedRows.redex.
Local Abbreviation diag:=DeletedApplication.diagram.
Local Abbreviation sub C S k z b y:=(row C S Substitute [k;z;b;y]).
Local Abbreviation sc C S n t:=(row C S Scope [n;t]).
Definition step V H c n x y:=BEx c (row (sh V) (sh H) Context [sh n;Var 0;sh x;sh y]).
Lemma step_ren V H c n x y f : rename_formula f (step V H c n x y) =
  step (rn f V) (rn f H) (rn f c) (rn f n) (rn f x) (rn f y).
Proof. unfold step,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term lift_rename];
  rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G V H c n d x y (fit:derives G (Le d c)) (r:derives G (row V H Context [n;d;x;y])) :
  derives G (step V H c n x y).
Proof. apply (ex_intro _ _ d);unfold inst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero];
  rewrite !instantiate_shift_term;apply and_intro;assumption. Qed.

Local Lemma at_fields G C S W R V H n k z a b u ar br ur l t y x
  (r:derives G (raw W R)) (m:derives G (TypingProgram.model V R (Succ W) H))
  (data:derives G (diag C S n k z u b t ur br l y)) (ann:derives G (sub C S k z a ar))
  (sx:derives G (sc W R n x)) (shape:derives G (Eq x (red ar br ur)))
  (rw:derives G (Le (it 153 C) W)) (tv:derives G (Le (Workspace.price C) V)) :
  derives G (step V H (Workspace.price C) n x y).
Proof.
  assert (original_arg:derives G (sc C S n z)) by field data.
  assert (arg:derives G (sub C S k z u ur)) by field data.
  assert (body:derives G (sub C S (Succ k) l b br)) by field data.
  assert (out:derives G (sub C S k z t y)) by field data.
  pose (regs:=SignedRows.regs [n;ar;br;ur;y]).
  assert (sm:Workspace.small G regs C).
  { intros [|[|[|[|[|i]]]]];cbn [regs SignedRows.regs nth];
    first [exact (Workspace.field _ _ _ _ _ 0 original_arg)|exact (Workspace.field _ _ _ _ _ 3 ann)|
           exact (Workspace.field _ _ _ _ _ 3 body)|exact (Workspace.field _ _ _ _ _ 3 arg)|
           exact (Workspace.field _ _ _ _ _ 3 out)|destruct i;apply zero]. }
  pose (subst0:=DeletedApplication.square G C S W R n k z u b t ur br l y C data r (sm 0) (sm 3) (sm 2) rw).
  assert (scoped:derives G (sc W R n (red ar br ur))).
  { eapply (ArithmeticFactTransport.transport _ _ _ _ [n;x]);[exact (eq_reflexivity _ _,(shape,tt))|exact sx]. }
  pose (app:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode W R n _ _ r scoped).
  pose (lam:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode W R n ar br r (and_left _ _ _ app)).
  pose (edge:=EquationStorage.store G V R (Succ W) H C EquationProgram.contract regs m sm tv
    (eq_reflexivity _ _) (and_intro _ _ _ (and_left _ _ _ lam) (and_intro _ _ _ (and_right _ _ _ lam)
      (and_intro _ _ _ (and_right _ _ _ app) (and_intro _ _ _ subst0 (eq_reflexivity _ _)))))).
  apply (put _ _ _ _ _ (SignedRows.contraction ar br ur));[exact (EquationStorage.field _ _ _ _ _ _ edge 1)|].
  eapply (ArithmeticFactTransport.transport _ _ _ _ [n;SignedRows.contraction ar br ur;red ar br ur;y]);
    [exact (eq_reflexivity _ _,(eq_reflexivity _ _,(symmetry _ _ _ shape,(eq_reflexivity _ _,tt))))|exact (fst edge)].
Qed.

Local Definition frame C S W R V H n k z b u t x y :=
  And (raw C S) (And (raw W R) (And (TypingProgram.model V R (Succ W) H)
  (And (Le k n) (And (sc C S (Succ (Succ n)) b) (And (sc C S (Succ n) u)
  (And (sc C S n z) (And (sub C S Zero u b t) (And (sub C S k z t y)
  (And (sc W R n x) (And (Le (it 153 C) W) (Le (Workspace.price C) V))))))))))).
Local Lemma frame_ren C S W R V H n k z b u t x y f : rename_formula f (frame C S W R V H n k z b u t x y) =
  frame (rn f C) (rn f S) (rn f W) (rn f R) (rn f V) (rn f H) (rn f n) (rn f k) (rn f z)
    (rn f b) (rn f u) (rn f t) (rn f x) (rn f y).
Proof. unfold frame,Workspace.price;cbn [rename_formula];rewrite !model_rename,model_ren,!fact_rename,
  !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac tail_at n p:=lazymatch n with 0=>constr:(p)|S ?i=>let q:=constr:(and_right _ _ _ p) in tail_at i q end.
Local Ltac take n p:=let q:=tail_at n p in exact (and_left _ _ _ q).
Local Ltac last n p:=let q:=tail_at n p in exact q.
Local Ltac normalized := rewrite step_ren;unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename.
Local Lemma in_operator G C S W R V H n k z A b u t x y fn ur
  (f:derives G (frame C S W R V H n k z b u t x y))
  (shape:derives G (Eq x (ap fn ur))) (left:derives G (sub C S k z (lam A b) fn))
  (right:derives G (sub C S k z u ur)) : derives G (step V H (Workspace.price C) n x y).
Proof.
  eapply (FullNodes.inspect G ArithmeticBinaryConstructors.LamNode C S k z A b fn _ (and_left _ _ _ f) left).
  intros J g ar br l mv fn_shape lift ann body;normalized.
  pose proof (mv _ f) as fld;rewrite frame_ren in fld.
  pose proof (mv _ right) as arg;rewrite fact_rename in arg.
  pose proof (mv _ shape) as top;cbn [rename_formula] in top;unfold ap in top;rewrite ArithmeticBinaryConstructors.binary_rename in top.
  eapply (at_fields J (rn g C) (rn g S) (rn g W) (rn g R) (rn g V) (rn g H) (rn g n) (rn g k)
    (rn g z) (rn g A) (rn g b) (rn g u) ar br (rn g ur) l (rn g t) (rn g y) (rn g x)).
  - take 1 fld.
  - take 2 fld.
  - unfold DeletedApplication.diagram.
    apply and_intro;[take 0 fld|apply and_intro;[take 3 fld|apply and_intro]].
    + take 4 fld.
    + apply and_intro;[take 5 fld|apply and_intro;[take 6 fld|apply and_intro]].
      * take 7 fld.
      * apply and_intro;[take 8 fld|apply and_intro;[exact lift|apply and_intro;[exact body|exact arg]]].
  - exact ann.
  - take 9 fld.
  - eapply ArithmeticEquality.transitivity;[exact top|apply ArithmeticBinaryConstructors.binary_equal;[exact fn_shape|apply eq_reflexivity]].
  - take 10 fld.
  - last 11 fld.
Qed.

Theorem root G C S W R V H n k z A b u t x y
  (src:derives G (raw C S)) (dst:derives G (raw W R)) (joint:derives G (TypingProgram.model V R (Succ W) H))
  (cut:derives G (Le k n)) (operand:derives G (sc C S n z))
  (original:derives G (sc C S (Succ n) (red A b u)))
  (beta:derives G (sub C S Zero u b t))
  (left:derives G (sub C S k z (red A b u) x)) (right:derives G (sub C S k z t y))
  (raw_room:derives G (Le (it 153 C) W)) (typing_room:derives G (Le (Workspace.price C) V)) :
  derives G (step V H (Workspace.price C) n x y).
Proof.
  pose (app:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode C S (Succ n) _ _ src original).
  pose (fn:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode C S (Succ n) A b src (and_left _ _ _ app)).
  pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.scope_limit (Var 0)) G (fun _=>C) C
    (fun _=>reflexive _ _)) as sc_price;rewrite ArithmeticScopeCarrier.scope_limit_subst in sc_price.
  assert (fit:derives G (Le (ArithmeticScopeCarrier.scope_limit C) W)).
  { eapply transitive;[exact sc_price|];eapply transitive;[|exact raw_room].
    apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
  pose (sz:=ArithmeticScopeCarrier.lift_fact _ _ _ _ _ Scope _ fit src dst operand).
  pose (fresh:=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ fit src dst cut original sz left).
  assert (ready:derives G (frame C S W R V H n k z b u t x y)).
  { unfold frame;repeat first [assumption|exact (and_right _ _ _ fn)|exact (and_right _ _ _ app)|apply and_intro]. }
  eapply (FullNodes.application G C S k z (lam A b) u x _ src left).
  intros J f op ur mv shape lhs rhs;normalized.
  pose proof (mv _ ready) as site;rewrite frame_ren in site.
  unfold lam in lhs;rewrite ArithmeticBinaryConstructors.binary_rename in lhs.
  exact (in_operator _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ site shape lhs rhs).
Qed.
Print Assumptions root.
