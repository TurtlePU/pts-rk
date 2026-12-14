(** Reinstall an abstraction at its original dependent product and grade. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassCertificateCost Require Double Composition Pricing Writes.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptCompactPassInput Require TypedWire.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOuterNodes Require Board Price.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition classifier(a:env):=prod(a 3)(a 4)(a 5)(a 7).
Definition marks(a:env)b:=lam(SubjectTags.grades(a 3)(a 4))b.
Definition source e (a:env) h:=HitTyping.incoming e(a 0)(a 1)(a 2)(Price.old a)(lam(a 5)(a 6))h(classifier a)(a 11).
Definition inner e (a:env) q t l:=HitTyping.pair e(Succ(a 0))(TypingProgram.extend(a 1)(a 5))(TypingProgram.extend(a 2)(a 9))q t l(a 7)(a 10).
Definition whole e (a:env) q t l:=HitTyping.pair e(a 0)(a 1)(a 2)(Price.new a t q)(lam(a 5)t)(marks a l)(classifier a)(a 11).
Definition before G e a:=premises G(e 13)(Succ(e 12))(recursive_rows intro_lam a).
Definition guards G e a:=premises G(e 11)(Succ(e 10))(original intro_lam a).
Lemma wire G e a h t l count q (m:derives G(HitTyping.models e))(old:before G e a)
 (pass:derives G(HitTyping.pass e(a 6)h t l count))(sub:derives G(inner e a q t l)):le G t(Q(e 12)).
Proof.
 pose(D:=TypingProgram.extend(a 1)(a 5));pose(E:=TypingProgram.extend(a 2)(a 9)).
 pose(p:=fun j=>nth j[e 12;e 13;e 10;e 11;e 6;e 7;e 2;e 3;e 16;e 17;e 18;e 19;Succ(e 4);a 6;h;Zero;
 t;l;count;Succ(a 0);D;E;a 8;a 7;a 10;D;E;q;a 7;a 10]Zero).
 apply(TypedWire.priced G p).
 apply and_intro;[apply and_intro;[exact(Settings.old_raw _ _ m)|exact(Settings.old_typing _ _ m)]|].
 apply and_intro;[apply and_intro;[exact(Settings.raw _ _ m)|exact(Settings.dest_typing _ _ m)]|].
 apply and_intro;[exact(Settings.phy_raw _ _ m)|apply and_intro;[exact(Settings.phy_pass _ _ m)|]].
 exact(and_intro _ _ _ pass(and_intro _ _ _(old 0 _ _ eq_refl)(and_left _ _ _ sub))).
Qed.
Definition destination(a:env)t q i:=match i with 6=>t|8=>q|_=>a i end.
Theorem write G e a h b t l count q (m:derives G(HitTyping.models e))(fund:derives G(RoundBudget.funding e))
 (parent:derives G(source e a h))(old:before G e a)(raw:guards G e a)
 (pass:derives G(HitTyping.pass e(a 6)b t l count))(sub:derives G(inner e a q t l))
 (key:derives G(Composition.ticket(e 20)(a 8)q)):
 derives G(And(whole e a q t l)(Composition.ticket(e 20)(Price.old a)(Price.new a t q))).
Proof.
 pose(orig:=and_left _ _ _ parent). pose(dest:=destination a t q).
 pose(V:=Board.old_raw G e fund).
 pose(small:=fun i=>transitive _ _ _ _(Workspace.field _ _ _ _ _ i orig)V).
 pose(fromkey:=fun j c (hit:nth_error(Price.slots a)j=Some c)=>transitive _ _ _ _
   (Price.member G CAbstraction _ _ _ hit)(small 3)).
 pose(passed:=fun i=>Settings.field G e _ _ i m pass).
 pose(cop:=Settings.original _ _ m).
 pose(dg:=raw 0 _ _ eq_refl);pose(cg:=raw 1 _ _ eq_refl);pose(mx:=raw 2 _ _ eq_refl).
 pose(sz:=fun i op xs (hit:nth_error(original intro_lam a)i=Some(op,xs)) j=>
   Workspace.field _ _ _ _ _ j(cop _ _ (raw i op xs hit))).
 pose(price:=Price.abstraction G(e 20)a t q(transitive _ _ _ _(Workspace.field _ _ _ _ _ 3 orig)(Board.old_v _ _ fund))
   (transitive _ _ _ _(wire _ _ _ _ _ _ _ _ m old pass sub)(Double.mono _ _ _(Board.old_v _ _ fund)))key).
 apply and_intro;[|exact price].
 apply(Writes.numbered _ _ _ _ _ _ _ SubjectTags.lambda_case dest l Zero
  (Settings.dest_typing _ _ m)(Settings.dest_labels _ _ m)(Board.six_room _ _ fund)(Board.marks_room _ _ fund)).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] hi notproof;cbn [TypingRows.arity Pricing.rule] in hi;
   first[exact(small 0)|exact(small 1)|exact(small 2)|exact(fromkey 0 _ eq_refl)|exact(fromkey 1 _ eq_refl)|
    exact(fromkey 2 _ eq_refl)|exact(passed 3)|exact(fromkey 4 _ eq_refl)|exact(sz 0 _ _ eq_refl 1)|
    exact(sz 1 _ _ eq_refl 1)|exact(small 6)|solve[exfalso;apply notproof;cbn;auto]|lia].
 - exact(passed 4).
 - apply zero.
 - exact(transitive _ _ _ _ (Board.cost _ _ fund _ _ (Workspace.field _ _ _ _ _ 3 orig)price)(ArithmeticTermTowerBounds.increasing 32 _ _)).
 - exact(and_intro _ _ _ (and_left _ _ _ sub)(eq_reflexivity _ _)).
 - exact(and_intro _ _ _ (cop _ _ dg)(and_intro _ _ _ (cop _ _ cg)(and_intro _ _ _ (cop _ _ mx)(eq_reflexivity _ _)))).
 - exact(and_intro _ _ _ (and_right _ _ _ sub)(eq_reflexivity _ _)).
Qed.
Print Assumptions write.
