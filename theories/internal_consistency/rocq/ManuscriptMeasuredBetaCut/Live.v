(** The opened typing branch of Frame.rel admits independent cuts on the
    subject and its classifier. It starts on the ordinary empty binder tape. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutSpine CutAppBase CutAppDescent CutCodomain CutRequests CutBranches ProductRows.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Root Original.
From ManuscriptFundedApplication Require Payment.
From ManuscriptFundedSource Require Fees.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row e:=(fact(e 2)(Succ(e 1))).
Local Abbreviation ext:=(binary GExtend).
Definition registers (e:env) t B x Y i:=nth i
 [e 15;ext(e 13)(e 14);e 12;e 13;e 16;Zero;Zero;Zero;Zero;Zero;Zero;Zero;Zero;t;B;Zero;x;Y;Zero]Zero.
Definition before (e:env)t B:=tj(e 15)(ext(e 13)(e 14))t B.
Definition after (e:env)x Y:=tj(e 12)(e 13)x Y.
Definition link G (e:env)t B x Y:=(
 derives G(CutRequests.match_frame Frame.rel true e(Root.tape e)(before e t B)(after e x Y)(CutCodomain.context e))*
 le G(Root.tape e)(e 0)* le G(after e x Y)(e 0))%type.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem from_cuts G e q t B x Y n g
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fees:derives G(Fees.conditions e))
 (root:derives G(Original.data e n g))(body:derives G(row e Tree[q;before e t B]))
 (sub:derives G(row e Substitute[Zero;e 16;t;x]))(family:derives G(row e Substitute[Zero;e 16;B;Y])):
 link G e t B x Y.
Proof.
 pose(w:=registers e t B x Y).
 pose(raw:=and_left _ _ _(and_right _ _ _ setup)).
 pose(av:=and_left _ _ _ setup). pose(dst:=and_left _ _ _ av).
 assert(wb:le G(e 1)(e 7))by(part geo).
 assert(bill:le G(Workspace.price(e 7))(e 5))by(part av).
 assert(same:derives G(Eq(e 0)(e 5)))by(part geo).
 pose(wq:=transitive _ _ _ _ wb(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 7))bill)).
 pose(w0:=right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)wq).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G(e 1)(e 5)(e 2)(e 6)k xs wq raw dst).
 assert(seedfit:le G(CutSpine.tip(CutAppBase.base e))(CutSpine.word e)).
 { apply CutAppDescent.tip_paid;intros i hi.
   pose proof(CutAppBase.field G e(CutAppBase.base e)i hi(and_left _ _ _ geo))as v.
   destruct(Nat.ltb i 2);[exact(transitive _ _ _ _ v wb)|exact v]. }
 assert(path:derives G(CutFrames.traces true e w(Root.tape e)(CutCodomain.context e)))by
   exact(and_intro _ _ _ (eq_reflexivity _ _)(CutSpine.begin_path _ true e _ seedfit)).
 pose(arg:=and_left _ _ _(and_right _ _ _(and_right _ _ _ setup))).
 pose(op:=two_equal _ _ _ _ _ _ _ _(eq_reflexivity _ _)
   (and_left _ _ _(and_right _ _ _(and_right _ _ _ geo)))arg).
 pose(ab:=CutCodomain.label_fields _ _ _ _ _ _ _ _ op).
 pose(bb:=CutCodomain.label_fields _ _ _ _ _ _ _ _ body).
 assert(fit:forall i,i<19->le G(w i)(e 0)).
 { intros i hi;eapply transitive;[|exact w0].
   do 19(destruct i as [|i];[unfold w,registers;cbn[nth];first[apply zero|exact(fst(fst ab))|exact(snd(fst ab))|
   exact(fst(fst bb))|exact(snd(fst bb))|exact(Workspace.field _ _ _ _ _ 1 sub)|
   exact(Workspace.field _ _ _ _ _ 2 sub)|exact(Workspace.field _ _ _ _ _ 3 sub)|
   exact(Workspace.field _ _ _ _ _ 2 family)|exact(Workspace.field _ _ _ _ _ 3 family)]|]);lia. }
 repeat split.
 - apply(Frame.request _ true _ w _ _ _ _ n fit path).
   + apply or_right,or_left. repeat first[apply eq_reflexivity|exact(copy _ _ sub)|exact(copy _ _ family)|apply and_intro].
   + apply(copy Natural[e 12;n]);part root.
   + apply(copy Context[n;e 13]);part root.
 - apply(Payment.tape _ true _ w _ _ path (zero _ _)wb).
   eapply right_equality;[exact(ArithmeticEquality.symmetry _ _ _ same)|].
   eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 261 1024);lia|part fees].
 - pose(v:=fun i=>nth i[e 12;e 13;x;Y]Zero).
   assert(small:Workspace.small G v(e 7)).
   { intros [|[|[|[|i]]]];try(destruct i;apply zero). all:eapply transitive;[|exact wb];
     first[exact(fst(fst ab))|exact(snd(fst ab))|exact(Workspace.field _ _ _ _ _ 3 sub)|
     exact(Workspace.field _ _ _ _ _ 3 family)]. }
   pose proof(Workspace.pay G(tj(Var 0)(Var 1)(Var 2)(Var 3))v(e 7) ltac:(vm_compute;lia)small)as h.
   rewrite ProductRows.tj_sub in h.
   exact(right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ same)(transitive _ _ _ _ h bill)).
Qed.
Print Assumptions from_cuts.
