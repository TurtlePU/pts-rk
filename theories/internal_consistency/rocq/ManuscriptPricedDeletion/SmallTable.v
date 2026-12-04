(** Split the compact trace receiver from the working six-rule receiver.
    Only the trace's own 256-level fee is charged to X. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptPassCertificateCost Require Double Rewrite.
From ManuscriptReachRoot Require Layout Test.
From ManuscriptReachDeletion Require Contract.
From ManuscriptCompactHit Require Prepared.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptPricedDeletion Require Leaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition params (p:env) B tail limit erased F X S i:=match i with
 |20=>B|21=>F|23=>X|24=>S|33=>tail|34=>limit|35=>erased|_=>p i end.
Definition clocks(w:env)d h i:=match i with 14=>d|15=>h|_=>w i end.
Record budget G F X S B arg body d h:Type:=Budget{
 trace_model:derives G(Rewrite.table X S); room:le G(it 256 F)X;
 limit:le G(Q(Double.score d h))(it 32 F);
 raw:le G B(Q d); operand:le G arg(Q d); original:le G body(Q h)}.
Lemma fixed_at G p B tail lim z F X S arg body d h (old:derives G(fixed p))(small:le G F(p 21))
 (paid:budget G F X S B arg body d h):derives G(fixed(params p B tail lim z F X S)).
Proof.
 destruct paid as [model address clock rawv argv bodyv].
 pose(incl:=ArithmeticTermTowerBounds.monotone 32 G _ _ small).
 apply and_intro;[exact(and_left _ _ _ old)|apply and_intro;[exact(and_left _ _ _(and_right _ _ _ old))|]].
 unfold receivers;cbn [together];repeat apply and_intro;
 first[exact(receiver _ p 0 _ eq_refl old)|exact(receiver _ p 1 _ eq_refl old)|exact(receiver _ p 2 _ eq_refl old)|
 exact model|exact(receiver _ p 4 _ eq_refl old)|exact(receiver _ p 5 _ eq_refl old)|exact address|
 exact(receiver _ p 7 _ eq_refl old)|exact(transitive _ _ _ _ incl(receiver _ p 8 _ eq_refl old))|
 exact(receiver _ p 9 _ eq_refl old)|exact(receiver _ p 10 _ eq_refl old)|
 exact(transitive _ _ _ _ incl(receiver _ p 11 _ eq_refl old))|exact(receiver _ p 12 _ eq_refl old)|apply eq_reflexivity].
Qed.
Definition output p a B F X S:=ManuscriptReachDeletion.Contract.written(params p B Zero Zero Zero F X S)a.
Theorem select G p next a k tail B bound z F X S d h (bank:Prepared.bank G p next)(check:Test.checked G p a)
 (shape:derives G(Eq(a 5)(unary(Leaves.tag k)tail)))
 (code:derives G(ErasureFunctionViews.erases(p 14)(p 15)(a 0)(a 11)z))
 (depth:le G(a 0)bound)(full:le G(a 13)bound)(donor:le G(it 512 bound)(p 12))
 (subject:le G(a 13)B)(marks:le G(a 14)B)(classifier:le G(a 15)B)(small:le G F(p 21))
 (paid:budget G F X S B(a 10)(a 5)d h):derives G(output p a B F X S).
Proof.
 pose(q:=params p B tail bound z F X S);pose(x:=Layout.coords a);pose(w:=Layout.request p a).
 pose(v:=clocks w d h);pose(env:=fixed_at G p B tail bound z F X S (a 10)(a 5)d h (Prepared.fixed _ _ _ bank)small paid).
 destruct check as [judgment req bounds prior]. destruct paid as [table fee limit0 base arg body].
 pose(local:=and_left _ _ _ req).
 assert(need:derives G(inputs q x v)).
 { apply and_intro;[apply and_intro;[|exact(and_right _ _ _ local)]|].
   - exact(and_intro _ _ _ (and_left _ _ _(and_left _ _ _ local))(and_intro _ _ _ subject(and_intro _ _ _ marks classifier))).
   - exact(and_intro _ _ _ base(and_intro _ _ _ arg(and_intro _ _ _ body limit0))). }
 assert(g:derives G(Leaves.guard k q x v)).
 { destruct k;[exact shape|exact shape|exact(and_intro _ _ _ shape(and_intro _ _ _ code(and_intro _ _ _ depth(and_intro _ _ _ full donor))))]. }
 pose(bill:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2 G(Double.score d h))
   (transitive _ _ _ _ limit0(receiver _ q 11 _ eq_refl env))).
 assert(fits:forall i,i<16->le G(v i)(q 25)).
 { intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]];try lia;
   first[exact(bounds _ hi)|exact(transitive _ _ _ _ (Double.operand G d h)bill)|exact(transitive _ _ _ _ (Double.source G d h)bill)]. }
 exact(Leaves.run k G q x v env(Prepared.old_six _ _ _ bank)judgment(eq_reflexivity _ _)fits g need).
Qed.
Print Assumptions select.
