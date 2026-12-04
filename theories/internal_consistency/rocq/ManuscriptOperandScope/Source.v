(** Recover Scope for both physical wires of any accepted six-rule typing
    judgment in a single fixed original model. Under an elimination the
    operator IH supplies the bare family, including its binder. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticContextSuccessorView ArithmeticScopeViews ArithmeticScopeConstructors
 ArithmeticFusedSymbolicVectorClock ArithmeticFactTransport.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptOperandScope Require Telescope Nodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation val:=ArithmeticFusedSymbolicVectorClock.value.
Definition bank(p:nat->term)i:=match i with 2=>p 3|3=>p 2|_=>p i end.
Definition both p n s t:=And(scope(p 4)(p 5)n s)(scope(p 4)(p 5)n t).
Definition schema:=both(fun i=>Var(7+i))(Var 1)(Var 4)(Var 5).
Lemma at_row p x:val 7 schema p x=both p(x 1)(x 4)(x 5).
Proof. unfold val,schema,both,scope,ShiftFrame.raw;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma retarget G p n n' s s' t t' (N:derives G(Eq n n'))(S:derives G(Eq s s'))(T:derives G(Eq t t'))
 (c:derives G(both p n s t)):derives G(both p n' s' t').
Proof. apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ N S(and_left _ _ _ c))|exact(two_equal _ _ _ _ _ _ _ _ N T(and_right _ _ _ c))]. Qed.
Lemma cases:TypingInduction.handles schema(Nodes.ready(bank Var)).
Proof.
 intros G p a x op member mdl setup row locals fields kids old I.
 rewrite Nodes.ready_sub in setup;pose(b:=bank p).
 assert(F:derives G(funded b))by exact(and_left _ _ _ setup).
 assert(wide:derives G(Le(ArithmeticScopeCarrier.scope_limit(b 4))(b 6)))by exact(and_right _ _ _ setup).
 pose(M:=base _ _ F);pose(r:=scope_raw _ _ M).
 rewrite at_row. eapply retarget;[exact(fields 0)|exact(fields 4)|exact(fields 5)|].
 pose(n0:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _(fields 0))(Workspace.field _ _ _ _ _ 0 row)).
 pose(s0:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _(fields 4))(Workspace.field _ _ _ _ _ 4 row)).
 pose(t0:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _(fields 5))(Workspace.field _ _ _ _ _ 5 row)).
 destruct op;cbn in member;try solve[exfalso;intuition discriminate].
 - apply and_intro.
   + apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ (a 4)r (old_mid _ b _ _ F(old 0 _ _ eq_refl))(eq_reflexivity _ _)(Nodes.head _ b F _ _ n0 s0)).
   + apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero r (Resources.digit _ b 0 F ltac:(vm_compute;lia))(eq_reflexivity _ _)(Nodes.head _ b F _ _ n0 t0)).
 - exact(Nodes.variable _ b F _ _ _ _ _ _ wide n0 s0 t0(kids 0 _ _ eq_refl)(old 0 _ _ eq_refl)(old 1 _ _ eq_refl)).
 - apply and_intro.
   + exact(Nodes.product _ b F _ _ _ _ _ _ _ n0 s0(old 0 _ _ eq_refl)(old 1 _ _ eq_refl)
     (Resources.source _ b _ _ _ F(kids 1 _ _ eq_refl))(Resources.source _ b _ _ _ F(kids 2 _ _ eq_refl))).
   + apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ (a 9)r(old_mid _ b _ _ F(old 3 _ _ eq_refl))(eq_reflexivity _ _)(Nodes.head _ b F _ _ n0 t0)).
 - pose proof(I 0 _ eq_refl)as body;rewrite at_row in body.
   pose(ctx:=Telescope.from_typing _ b _ _ _ _ _ _ _ F(kids 0 _ _ eq_refl)).
   pose(dom:=and_right _ _ _ (ArithmeticContextSuccessorView.children G(b 4)(b 5)(a 0)(a 1)(a 5)r ctx)).
   apply and_intro.
   + exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ r dom(and_left _ _ _ body)(Nodes.head _ b F _ _ n0 s0)).
   + exact(Nodes.product _ b F _ _ _ _ _ _ _ n0 t0(old 0 _ _ eq_refl)(old 1 _ _ eq_refl)dom(and_right _ _ _ body)).
 - pose proof(I 0 _ eq_refl)as fn;pose proof(I 1 _ eq_refl)as arg;rewrite at_row in fn,arg.
   pose(fam:=and_right _ _ _ (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ r(and_right _ _ _ fn))).
   apply and_intro.
   + exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ r(and_left _ _ _ fn)(and_left _ _ _ arg)(Nodes.head _ b F _ _ n0 s0)).
   + exact(Nodes.application _ b F _ _ _ _ wide n0 t0(and_left _ _ _ arg)fam(old 3 _ _ eq_refl)).
 - pose proof(I 0 _ eq_refl)as child;rewrite at_row in child;apply and_intro;[exact(and_left _ _ _ child)|exact(Resources.source _ b _ _ _ F(kids 2 _ _ eq_refl))].
Qed.
Theorem from_typing G a n D E c u T g (F:derives G(Nodes.ready a))(J:derives G(typed(a 0)(a 1)n D E c u T g)):
 derives G(And(scope(a 4)(a 5)n u)(scope(a 4)(a 5)n T)).
Proof.
 pose(p:=bank a);pose(x:=fun i=>nth i[c;n;D;E;u;T;g]Zero).
 pose(h:=TypingInduction.over_typing schema(Nodes.ready(bank Var)) ltac:(apply bounded_and;apply fact_bounded)cases G p x
 (source_six _ _(base _ _(and_left _ _ _ F)))ltac:(rewrite Nodes.ready_sub;exact F)J).
 rewrite at_row in h;exact h.
Qed.
Print Assumptions from_typing.
