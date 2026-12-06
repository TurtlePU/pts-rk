(** Instantiate only the recursive observations retained by the physical
    tagger. Lambda slot 1 and conversion's equality proof stay in the code. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptArithmeticDecoration Require Storage SubjectTags TagInduction.
From ManuscriptShiftNodes Require Node Physical Endpoint.
From ManuscriptShiftSchema Require Schema.
From ManuscriptShiftSyntax Require Ports.
From ManuscriptShiftHandler Require Slots.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts SubjectTags.
Local Ltac call_slot i up rows inc left right image fee amt:=
 let row:=constr:(rows i ltac:(cbn[TagInduction.selected In];intuition))in
 lazymatch type of row with derives ?G(Slots.data ?e ?c _ ?p _ ?parent)=>
 let go:=constr:(@Slots.invoke G e c p parent)in
 eapply(go _ _ _ _ _ _ _ _ up _ _ _ _ _ _);[exact row|exact inc|exact left|exact right|exact image|exact fee|exact amt] end.
Theorem run G e op a b ps qs k d l r
 (inc:derives G(Le(e 1)(e 5)))(rows:Slots.all_rows G e op a b ps qs)
 (left:Physical.children G(Storage.ceiling(e 1))(e 21)op ps l)
 (right:Physical.children G(Storage.ceiling(e 5))(e 22)op qs r)
 (split:Ports.inputs G(e 23)(e 24)k d op a b)
 (fee:derives G(Le(Add k(Node.key op a ps))(e 5)))(amt:derives G(Le d(e 5))):
 Endpoint.inputs G(e 23)(e 24)k d op a b l r.
Proof.
 destruct op;[exact split|exact split| | | |].
 1-3:destruct left as [l0 l1],right as [r0 r1],split as [s0 s1];split.
 - call_slot 0 false rows inc l0 r0 s0 fee amt.
 - call_slot 1 true rows inc l1 r1 s1 fee amt.
 - call_slot 0 false rows inc l0 r0 s0 fee amt.
 - call_slot 2 true rows inc l1 r1 s1 fee amt.
 - call_slot 0 false rows inc l0 r0 s0 fee amt.
 - call_slot 1 false rows inc l1 r1 s1 fee amt.
 - call_slot 0 false rows inc left right split fee amt.
Qed.
Print Assumptions run.
