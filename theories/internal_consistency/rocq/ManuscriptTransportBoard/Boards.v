(** Both replay tables and their observers. The middle tagger is a single
    table on the first raw output width and is reused by the second stage. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
From ManuscriptFullCutFunding Require Tables.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptMeasuredRoot Require Start Root.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets Storage.
From ManuscriptShiftNodes Require Edges Space.
From ManuscriptShiftAllocator Require Receiver.
From ManuscriptCutOffset Require Allocate Bank Price.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition registers S H O T U F P (i:nat):=nth i [S;H;O;T;U;F;P]Zero.
Definition deck W Q V U (a:env):=And(Three.models Q V U(a 0)(a 1)(a 2))
 (And(Receiver.bundle W Q(a 0)(a 3)(a 4)(a 5))(model(Space.width W Q)(a 6)(Succ(Space.width W Q)))).
Lemma moved W Q V U a f:rename_formula f(deck W Q V U a)=deck(rn f W)(rn f Q)(rn f V)(rn f U)(act f a).
Proof. unfold deck,Three.models,Receiver.bundle,Edges.graph;cbn [rename_formula];rewrite !model_rename,Depth.model_ren,
 !ArithmeticOffsetShiftProgram.model_rename,!TagInductionRules.model_ren,Receiver.width_ren;reflexivity. Qed.
Lemma open_deck G W Q V U Z
 (go:forall J f,mv G J f->forall a,derives J(deck(rn f W)(rn f Q)(rn f V)(rn f U)a)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Tables.open_tables G Q V U(Storage.ceiling W)(Storage.ceiling Q)(Space.width W Q)).
 intros J f m S H O T T' P F rows. rewrite !TagPackets.ceiling_ren,Receiver.width_ren in rows.
 destruct rows as [board old new raw graph _ _ _ _ _ _ _].
 exact(go J f m(registers S H O T T' F P)(and_intro _ _ _ board(and_intro _ _ _
   (and_intro _ _ _ old(and_intro _ _ _ new graph))raw))).
Qed.
Definition before W a:=Board.Q W a.
Definition after W a b:=Start.raw_width(before W a)b.
Definition first W a:=deck W(before W a)(Board.V W a)(Board.U W).
Definition second W a b:=deck(before W a)(after W a b)(Start.depth_width(before W a)b)(Board.U(before W a)).
Lemma first_ren W a e f:rename_formula f(first W a e)=first(rn f W)(rn f a)(act f e).
Proof. unfold first,before,Board.U;rewrite moved,Board.q_ren,Board.v_ren,Allocate.images_ren;reflexivity. Qed.
Lemma second_ren W a b e f:rename_formula f(second W a b e)=second(rn f W)(rn f a)(rn f b)(act f e).
Proof. unfold second,after,before,Board.U;rewrite moved,Root.q_ren,Root.v_ren,Allocate.images_ren,Board.q_ren;reflexivity. Qed.
Definition share (a b:env) (i:nat):=if Nat.eqb i 3 then a 4 else b i.
Lemma shared G W a b s t (old:derives G(first W a s))(new:derives G(second W a b t)):
 derives G(second W a b(share s t)).
Proof.
 pose(tags:=and_left _ _ _(and_right _ _ _(and_left _ _ _(and_right _ _ _ old)))).
 pose(bundle:=and_left _ _ _(and_right _ _ _ new)).
 exact(and_intro _ _ _(and_left _ _ _ new)(and_intro _ _ _(and_intro _ _ _ tags(and_right _ _ _ bundle))
   (and_right _ _ _(and_right _ _ _ new)))).
Qed.
Definition use G W a b Z:=forall J f,mv G J f->forall s t v,
 derives J(first(rn f W)(rn f a)s)->derives J(second(rn f W)(rn f a)(rn f b)(share s t))->
 derives J(ArithmeticOffsetSubstitutionSetup.conditions(Bank.instance(rn f W)(before(rn f W)(rn f a))(s 0)v))->
 derives J(rename_formula f Z).
Theorem open_two G W a b Z (go:use G W a b Z):derives G Z.
Proof.
 eapply(open_deck G W(before W a)(Board.V W a)(Board.U W));intros J f m s first0.
 unfold before,Board.U in first0;rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in first0.
 change(derives J(first(rn f W)(rn f a)s))in first0.
 eapply(open_deck J(before(rn f W)(rn f a))(after(rn f W)(rn f a)(rn f b))
   (Start.depth_width(before(rn f W)(rn f a))(rn f b))(Board.U(before(rn f W)(rn f a)))).
 intros I g mg t second0. unfold before,after,Board.U in second0;
 rewrite Root.q_ren,Root.v_ren,Allocate.images_ren,Board.q_ren in second0.
 pose proof(mg _ first0)as first1;rewrite first_ren in first1.
 pose(one:=and_left _ _ _ first1). pose(dst:=and_left _ _ _ one).
 pose(floor:=ArithmeticAdditionCancellation.extend_right I
   (ArithmeticTermTowerBounds.iterate 1024(Board.b(rn g(rn f W))))
   (Add(rn g(rn f a))(GraftBudget.limit(Workspace.price(Board.b(rn g(rn f W))))(rn g(rn f a))))).
 eapply(Allocate.with_bank I _ _ _ _ dst (transitive _ _ _ _ (Price.scheduled _ _)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 _ _)floor))).
 intros L l ml v bank. pose proof(ml _ first1)as one';rewrite first_ren in one'.
 change(derives I(second(rn g(rn f W))(rn g(rn f a))(rn g(rn f b))t))in second0.
 pose proof(ml _ second0)as two';rewrite second_ren in two'.
 unfold before in bank;rewrite Board.q_ren in bank.
 rewrite !ArithmeticEquality.rename_term_comp in one'. rewrite !ArithmeticEquality.rename_term_comp in two'. rewrite !ArithmeticEquality.rename_term_comp in bank.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 assert(chain:mv G L(fun i=>l(g(f i))))by(intros A pr;pose proof(ml _ (mg _ (m _ pr)))as ret;rewrite !ArithmeticDomainSyntax.rename_formula_comp in ret;exact ret).
 exact(go L(fun i=>l(g(f i))) chain (act l(act g s))(act l t)v one'(shared _ _ _ _ _ _ one' two')bank).

Qed.
Print Assumptions open_two.
