(** In the first replay board, weaken the actual signed domain edge and
    convert the newest variable to the shift of the previous declaration. *)
From Stdlib Require Import List Lia PeanoNat.
From ManuscriptMeasuredRebase Require Insertion Action.
From ManuscriptChangedDomain Require Borrowed Newest.
From ManuscriptFormationGraph Require CutCollect CutState MeasuredRow.
From ManuscriptStandaloneWeak Require Site Prefix.
From ManuscriptCutOffset Require Actions.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticScopeConstructors ArithmeticShiftConstructors
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation U:=(unary TSort).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition regs (a:env) i:=nth i[a 0;a 1;a 2;a 3;a 9;a 4;a 5;a 6;a 13;a 15]Zero.
Definition operand(a:env):=tj(a 3)(ext(a 1)(a 4))Newest.fresh(a 13).
Definition height(a:env) d:=Succ(Succ(Insertion.ceiling a d)).
Theorem run G B R V0 H0 a cap S H K v d (W:=Workspace.price B)(e:=Insertion.window W R a cap S H K)
 (D:Site.rows G W R V0 H0 a)(src:derives G(model W R(Succ W)))
 (inputs:forall i,i<17->le G(a i)B)(bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))
 (phase:Insertion.prepared G e a)
 (domain:derives G(row W R Tree[d;ej(a 0)(a 1)(a 9)(a 4)(U(a 5))]))
 (budget:le G(height a d)cap):
 derives G(CutState.answer e(operand a)(height a d)).
Proof.
 destruct phase as [geo setup fees roots layout ctx store action].
 pose(fund:=and_left _ _ _ setup);pose(dst:=and_left _ _ _ fund).
 pose(syn:=fun i=>if Nat.ltb i 17 then a i else Zero).
 assert(small:Workspace.small G syn B).
 { intro i;unfold syn;destruct(Nat.ltb i 17)eqn:eq;[apply inputs,Nat.ltb_lt,eq|apply zero]. }
 pose(bw:=ArithmeticTermTowerBounds.increasing 256 G B).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(rawfloor:=and_left _ _ _(and_right _ _ _ fees)).
 pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))rawfloor).
 pose(wq:=transitive _ _ _ _ wb bq).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G W(e 5)R S k xs wq src dst).
 pose(off:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geo))))).
 pose(one:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(a 2)))(Workspace.field _ _ _ _ _ 1(Site.ds D))).
 pose(new:=Action.write G e v(a 2)Zero(a 4)(a 15)src bank off(reflexive _ _)one(zero _ _)(Site.sc D)(copy _ _ (Site.decl_shift D))).
 pose(us:=ArithmeticScopeConstructors.leaf G false W R(a 2)(a 5)(a 6)src(Site.grade D)(eq_reflexivity _ _)
  (Workspace.pay G(invoke Scope[Var 2;U(Var 5)])syn B ltac:(vm_compute;lia)small)).
 pose(sh:=ArithmeticShiftConstructors.copy G false W R Zero(a 5)(a 6)src(Site.grade D)(eq_reflexivity _ _)
  (Workspace.pay G(invoke Shift[Zero;U(Var 5);U(Var 5)])syn B ltac:(vm_compute;lia)small)).
 pose(rank:=Action.write G e v(a 2)Zero(U(a 5))(U(a 5))src bank off(reflexive _ _)one(zero _ _)us(copy _ _ sh)).
 pose(label:=transitive _ _ _ _ (Workspace.pay G(ej(Var 3)(ext(Var 1)(Var 4))(Var 13)(Var 15)(U(Var 5)))syn B ltac:(vm_compute;lia)small)wq).
 pose(a':=Prefix.next e(a 16)(a 13)(a 15)(a 4)).
 pose(T:=Prefix.tape e(a 16)(a 13)(a 15)(a 4)).
 pose(allow:=transitive _ _ _ _ (successor_right _ _ _ (successor_right _ _ _ (reflexive G(Insertion.ceiling a d))))budget).
 pose(edge:=Borrowed.weak G e a' T _ _ _ (a 2)(a 6)(Succ(a 2))d _ _ _ _ _ _ _ _ geo setup fees roots layout one
   (copy _ _(Site.ds D))ctx domain action new rank label store allow).
 pose(seed:=CutState.put G e(Insertion.seed a)(Insertion.ceiling a d)(Insertion.key a)(Succ(a 8))store
  (ArithmeticAdditionCancellation.extend_right _ _ _)(transitive _ _ _ _ allow(CutBranches.cap_width _ _ setup))).
 assert(fit:Workspace.small G(regs a)W).
 { intros i;do 10(destruct i as [|i];[unfold regs;cbn[nth];eapply transitive;[apply inputs;lia|exact bw]|]);destruct i;apply zero. }
 pose(data:=Newest.Input G W R(regs a)(Site.dn D)(Site.ctx D)(Site.ds D)(Site.subject D)(Site.sc D)(Site.grade D)).
 exact(Newest.from_lifted src data fund(reflexive G W)fit
   (ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G W)(copy _ _ (Site.left_shift D))(copy _ _ (Site.decl_shift D))
   (Insertion.ceiling a d)budget seed edge).
Qed.
Print Assumptions run.
