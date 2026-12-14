(** Replace the bare root anchor by the live request on the actual fresh
    tape, with its destination depth and context installed in the receiver. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutCodomain CutSpine CutBinder CutBranches CutCollect CutInitial.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticTermTowerBounds ArithmeticModelCarrier
 ArithmeticFusedSymbolicVectorEquality ArithmeticFormulaSubstitution ArithmeticCallSyntax ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation row e op xs:=(fact(e 2)(Succ(e 1))op xs).
Definition tape(e:env):=CutBinder.fresh_tape e(CutSpine.cut_base e).
Definition live(e:env) j out seed:=RoundLogic.call(Frame.opened true)[tape e;j;out;seed]e.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Section Enter.
Context G (e:env)(geometry:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e)).
Let old:=and_left _ _ _(and_right _ _ _ setup).
Let avail:=and_left _ _ _ setup.
Let raw:=and_left _ _ _ avail.
Let width:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geometry)))).
Let fee:=and_left _ _ _(and_right _ _ _(and_right _ _ _ avail)).
Let same:=and_left _ _ _(and_right _ _ _ geometry).
Let operand:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)
 (and_left _ _ _(and_right _ _ _(and_right _ _ _ geometry)))(and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).

Theorem from_rows n g c y (inputs:derives G(Original.data e n g))
 (family:derives G(row e Tree[c;CutCodomain.old e]))
 (sub:derives G(row e Substitute[Zero;e 16;e 17;y])):
 derives G(live e(CutCodomain.old e)(CutCodomain.dest e y)(CutCodomain.context e)).
Proof.
 assert(scope:derives G(row e Scope[n;e 16]))by(part inputs).
 assert(rank:derives G(row e Natural[e 18;g]))by(part inputs).
 pose(layout:=CutInitial.from_rows G e y n g (e 9)c old raw width fee rank scope operand family sub).
 pose(WQ:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))fee)).
 pose(within:=right_equality _ _ _ _ (symmetry _ _ _ same)WQ).
 pose(arg:=CutCodomain.label_fields _ _ _ _ _ _ _ _ operand);pose(body:=CutCodomain.label_fields _ _ _ _ _ _ _ _ family).
 unfold live;rewrite Frame.opened_at.
 eapply(RoundLogic.introduce G 19 _ _ _ _ (CutInitial.registers e y)).
 - intros i idx;eapply transitive;[|exact within].
   do 19 (destruct i as [|i];[unfold CutInitial.registers;cbn [nth];first
     [apply zero|exact(fst(fst body))|exact(snd(fst body))|exact(fst(fst arg))|exact(snd(fst arg))|
      exact(Workspace.field _ _ _ _ _ 1 scope)|exact(Workspace.field _ _ _ _ _ 2 sub)|
      exact(Workspace.field _ _ _ _ _ 3 sub)|exact(snd body)]|]);lia.
 - rewrite Frame.packet;apply and_intro;[exact layout|].
   apply(Frame.validate G e(e 12)(e 13)n);eapply ArithmeticModelCarrier.original_fact;
   first[exact WQ|exact old|exact raw|part inputs].
Qed.

Theorem at_anchor n g c y j out seed(inputs:derives G(Original.data e n g))
 (family:derives G(row e Tree[c;j]))(anchor:derives G(CutCodomain.anchor e y j out seed)):
 derives G(live e j out seed).
Proof.
 pose(a:=and_left _ _ _ anchor);pose(b:=and_left _ _ _(and_right _ _ _ anchor));
 pose(s:=and_left _ _ _(and_right _ _ _(and_right _ _ _ anchor))).
 pose(fam:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)a family).
 pose(root:=from_rows n g c y inputs fam(and_right _ _ _(and_right _ _ _(and_right _ _ _ anchor)))).
 pose(before:=fields[tape e;CutCodomain.old e;CutCodomain.dest e y;CutCodomain.context e]e).
 pose(after:=fields[tape e;j;out;seed]e).
 assert(eq:forall i,i<4->derives G(Eq(before i)(after i))).
 { intros [|[|[|[|i]]]] idx;try lia;first[exact(symmetry _ _ _ a)|exact(symmetry _ _ _ b)|exact(symmetry _ _ _ s)|apply eq_reflexivity]. }
 pose(moved:=ArithmeticFusedSymbolicVectorEquality.prefix G 4 before after(Frame.opened true)eq root).
 assert(all:subst_formula(ArithmeticFusedSymbolicVectorEquality.mix 4 before after)(Frame.opened true)=live e j out seed).
 { apply ArithmeticFormulaSubstitution.subst_formula_ext;intros [|[|[|[|i]]]];reflexivity. }
 rewrite all in moved;exact moved.
Qed.
Theorem from_application n f y i vi g max mx c
 (application:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.application(Original.app e n f y)))
 (formation:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.product(Original.product e n i vi g max mx)))
 (family:derives G(row e Tree[c;CutCodomain.old e])):
 derives G(live e(CutCodomain.old e)(CutCodomain.dest e y)(CutCodomain.context e)).
Proof.
 pose(guard:=Original.from_guards _ _ _ _ _ _ _ _ _ _ application formation);
 exact(from_rows _ _ _ _ (and_left _ _ _ guard)family(and_right _ _ _ guard)).
Qed.
End Enter.
Print Assumptions at_anchor.
Print Assumptions from_application.
