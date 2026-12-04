(** Allocate the remaining images from their own physical scope rows. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFundedBinders Require Source Plan Shape Children Guards Collect.
From ManuscriptFundedImages Require Packet.
From ManuscriptFundedStructural Require Stage Envelope.
From ManuscriptFormationGraph Require CutAppDescent.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Theorem run G k mode e v s a ps n g tape w m dm l A h Z
 (D:Stage.data G(Shape.rule k)mode e v s a ps n g tape w m)
 (header:Plan.header G mode e w m(a 4)dm l A)(pred:derives G(Eq(Succ h)s))
 (use:Envelope.consume G(Shape.rule k)mode e v s a ps Z):derives G Z.
Proof.
 pose(b:=CutAppDescent.below w(a 3)dm l(a 4)A).
 pose(ws:=fun i=>Children.wire k i w b).
 pose(ns:=fun i=>Guards.depth k i m).
 pose(I:=Plan.inner D header).
 assert(ask:forall i,5<=i<S(Shape.last_term k)->derives G(Packet.result mode e(ws i)(ns i)(a i))).
 { intros i idx;pose proof(snd(Source.guard D)i ltac:(lia))as sc.
   unfold ns,ws,Guards.depth,Children.wire in *;destruct(Nat.ltb i(Shape.inner_start k)).
   - exact(Source.generate G mode e w tape(v 6)n g(a 2)m(a i)(Stage.setup D)(Stage.geometry D)(Stage.fees D)
     (Stage.roots D)(Stage.history D)(Source.at_depth D)(Stage.num D)sc).
   - exact(Source.generate G mode e b _ (v 6)n g(Succ(a 2))(Succ m)(a i)(Stage.setup D)(Stage.geometry D)(Stage.fees D)
     (Stage.roots D)(fst(fst(fst(fst I))))(snd(fst(Source.guard D)))(snd(fst I))sc). }
 apply(Collect.fill G mode e ws ns a 5(S(Shape.last_term k))Z ask).
 intros J f vals mv0 rest.
 pose(M:=Stage.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose(H:=Plan.move _ _ _ _ _ _ _ _ _ _ _ mv0 header).
 pose(im:=fun i=>if Nat.eq_dec i 4 then rn f A else vals i).
 apply(Envelope.finish _ _ _ _ _ _ _ _ _ (Envelope.next _ _ _ _ _ _ _ _ _ _ _ mv0 use)).
 apply(Plan.run J k mode(act f e)(act f v)(rn f s)(act f a)(map(rn f)ps)(rn f n)(rn f g)(rn f tape)(act f w)(rn f m)
  (rn f dm)(rn f l)(rn f h)im M H(mv0 _ pred)).
 intros i idx;unfold im;destruct(Nat.eq_dec i 4)as [->|other].
 - destruct k;exact(Plan.domain_row H).
 - pose proof(rest i ltac:(lia))as R;unfold Collect.selected,ws,ns,Guards.depth,Children.wire in R|-*;
   destruct(Nat.ltb i(Shape.inner_start k));exact R.
Qed.
Print Assumptions run.
