(** Compare the decodings on the active tape and, when the operand is
    borrowed, on the cut prefix that supplies its new context. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedDepth Require Import DepthRows Tape Edges.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppDescent CutAppTips CutBranches.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticNumericFiniteModel ArithmeticModelCarrier
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Abbreviation old e d n:=(fact(e 2)(Succ(e 1))Natural[d;n]).
Local Ltac pull h:=first[exact h|exact(L _ _ _ h)|let r:=constr:(R _ _ _ h)in pull r].
Definition target (cut:bool)(w:env)n0 n:=if cut then Add n0(w 5) else Add n(w 4).
Record facts G (cut:bool)(e w:env)n0 n : Set := Facts {
 current:derives G(num e(w 2)(target cut w n0 n));
 alignment:derives G(if cut then Eq n(Succ(target cut w n0 n)) else Eq(target cut w n0 n)(Add n(w 4)));
 cutoff:derives G(Le(w 5)(if cut then target cut w n0 n else n));
 crossings:derives G(Le(w 5)(e 1));
 amount:derives G(if cut then Eq Zero Zero else And(Eq(w 4)(w 7))(Le(w 4)(e 1)))
}.
Arguments current {_ _ _ _ _ _} _.
Arguments alignment {_ _ _ _ _ _} _.
Arguments cutoff {_ _ _ _ _ _} _.
Arguments crossings {_ _ _ _ _ _} _.
Arguments amount {_ _ _ _ _ _} _.
Lemma add_swap G a b c:derives G(Eq(Add(Add a b)c)(Add(Add a c)b)).
Proof. eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.addition_right,ArithmeticAdditionOrder.commutative|].
 apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative. Qed.

Theorem from_frame G mode e w tape seed n0 n
 (setup:derives G(CutBranches.setup e))(geom:derives G(CutFrames.geometry e))
 (trace:derives G(CutFrames.traces mode e w tape seed))
 (root:derives G(old e(e 12)n0))(root_succ:derives G(old e(e 15)(Succ n0)))
 (at_depth:derives G(old e(w 0)n)):facts G mode e w n0 n.
Proof.
 pose(orig:=L _ _ _(R _ _ _ setup));pose(fees:=L _ _ _ setup);pose(dst:=L _ _ _ fees).
 assert(wb:derives G(Le(e 1)(e 7)))by pull geom.
 assert(room:derives G(Le(CutSpine.word e)(e 5)))by pull fees.
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))room)).
 pose(lift:=fun d v (r:derives G(old e d v))=>ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)Natural[d;v]wq orig dst r).
 pose(physical:=lift _ _ at_depth);pose(fund:=and_intro _ _ _ dst room).
 assert(seedfit:derives G(Le(CutSpine.tip(CutAppBase.base e))(CutSpine.word e))).
 { apply CutAppDescent.tip_paid;intros j h.
   pose proof(CutAppBase.field G e(CutAppBase.base e)j h(L _ _ _ geom))as fit.
   destruct(Nat.ltb j 2);[exact(transitive _ _ _ _ fit wb)|exact fit]. }
 assert(seednums:derives G(nums true e(CutAppBase.base e)(Succ n0)n0 Zero))by
   exact(and_intro _ _ _ (lift _ _ root_succ)(and_intro _ _ _(lift _ _ root)(eq_reflexivity _ _))).
 assert(nsmall:derives G(Le n(e 1))).
 { exact(Workspace.field _ _ _ _ _ 1 at_depth). }
 destruct mode.
 - pose(h:=Tape.decoded G true e tape(w 5)(CutAppBase.base e)w (Succ n0)n0 Zero fund seedfit seednums(R _ _ _ trace)).
   pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst physical(L _ _ _ h)).
   pose(kold:=ArithmeticDigitBounds.extend_left G(Succ n0)(w 5)).
   constructor;cbn[target].
   + exact(L _ _ _(R _ _ _ h)).
   + eapply ArithmeticEquality.transitivity;[exact eq|apply ArithmeticSuccessorDeductions.left_successor].
   + apply ArithmeticDigitBounds.extend_left.
   + exact(transitive _ _ _ _ (right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq) kold)nsmall).
   + apply eq_reflexivity.
 - pose(data:=R _ _ _ trace);pose(hist:=R _ _ _ data).
   pose(prev:=Tape.decoded G true e(w 6)(w 7)(CutAppBase.base e)(CutAppTips.prefix w)(Succ n0)n0 Zero fund seedfit seednums(L _ _ _ hist)).
   pose(cut:=CutAppBase.tip _ true _ _ _ _ _ (L _ _ _ geom)(L _ _ _ hist)).
   pose(op:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) (L _ _ _(R _ _ _(R _ _ _ geom)))(L _ _ _(R _ _ _(R _ _ _ setup)))).
   pose(args:=ManuscriptFormationGraph.CutCodomain.label_fields _ _ _ _ _ _ _ _ op).
   assert(bfit:derives G(Le(CutSpine.tip(CutAppTips.borrowed e w))(CutSpine.word e))).
   { apply CutAppDescent.tip_paid;intros [|[|[|[|[|j]]]]] small;try lia.
     3:exact(CutAppBase.field _ _ (CutAppTips.prefix w) 2 ltac:(lia)cut).
     3:exact(CutAppBase.field _ _ (CutAppTips.prefix w) 3 ltac:(lia)cut).
     all:eapply transitive;[|exact wb];first[exact(fst(fst args))|exact(snd(fst args))|exact(L _ _ _ data)]. }
   pose(begin:=and_intro _ _ _(lift _ _ root)(and_intro _ _ _ (L _ _ _(R _ _ _ prev))(eq_reflexivity G(w 7)))).
   pose(h:=Tape.decoded G false e tape(w 5)(CutAppTips.borrowed e w)w n0(Add n0(w 7))(w 7)fund bfit begin(R _ _ _ hist)).
   pose(eq:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst physical(L _ _ _ h)).
   pose(c:=R _ _ _(R _ _ _ h)).
   pose(bound:=right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq)(ArithmeticDigitBounds.extend_left G n0(w 5))).
   constructor;cbn[target].
   + eapply two_equal;[apply eq_reflexivity| |exact(L _ _ _(R _ _ _ h))].
     eapply ArithmeticEquality.transitivity;[apply add_swap|].
     apply ArithmeticEquality.addition;apply ArithmeticEquality.symmetry;assumption.
   + apply eq_reflexivity.
   + exact bound.
   + exact(transitive _ _ _ _ bound nsmall).
   + exact(and_intro _ _ _ c(left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ c)(L _ _ _ data))).
Qed.
Print Assumptions from_frame.
