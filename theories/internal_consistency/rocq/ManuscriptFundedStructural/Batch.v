(** Choose the actual images of all the original fields at one occurrence. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticClauseRenaming ArithmeticArgumentPruning ArithmeticOffsetShiftProgram.
From ManuscriptFundedImages Require Packet.
From ManuscriptFundedVisit Require Live.
From ManuscriptFundedApplication Require Images.
From ManuscriptFormationGraph Require CutSpine.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Definition cell mode(e w:env)m x y:=And(Le y(e 7))
 (And(CutSpine.act_term mode e(w 5)(w 4)x y)(fact(e 6)(Succ(e 5))Scope[m;y])).
Lemma moved mode e w m x y f:rename_formula f(cell mode e w m x y)=cell mode(act f e)(act f w)(rn f m)(rn f x)(rn f y).
Proof. unfold cell;cbn [rename_formula];rewrite Images.moved,fact_rename;reflexivity. Qed.
Lemma take k G mode e w m (xs:env) Z
 (offers:forall i,i<k->derives G(Packet.result mode e w m(xs i)))
 (use:forall J f,mv G J f->forall ys:env,(forall i,i<k->derives J(cell mode(act f e)(act f w)(rn f m)(rn f(xs i))(ys i)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 revert G e w m xs Z offers use;induction k as [|k ih];intros.
 - rewrite <-(ArithmeticInductionSyntax.rename_identity Z);assert(mv0:mv G G id)by(intros A d;rewrite ArithmeticInductionSyntax.rename_identity;exact d);apply(use G id mv0 (fun _=>Zero));lia.
 - eapply(Packet.read _ _ _ _ _ _ _ (offers k ltac:(lia)));intros J f mv0 y paid im scope.
   eapply(ih J(act f e)(act f w)(rn f m)(act f xs)(rename_formula f Z)).
   + intros i hi;pose proof(mv0 _ (offers i ltac:(lia)))as offered;rewrite Packet.moved in offered;exact offered.
   + intros K l mv1 ys previous;rewrite ArithmeticDomainSyntax.rename_formula_comp;
     apply(use K (fun i=>l(f i))(Live.compose _ _ _ _ _ mv0 mv1)(fun i=>if Nat.eq_dec i k then rn l y else ys i)).
     intros i hi;destruct(Nat.eq_dec i k)as [->|ne].
     * pose(C:=and_intro _ _ _ paid(and_intro _ _ _ im scope)).
       assert(c:derives J(cell mode(act f e)(act f w)(rn f m)(rn f(xs k))y))by exact C.
       pose proof(mv1 _ c)as out;rewrite moved in out.
       destruct mode;unfold cell,CutSpine.act_term,ArithmeticOffsetShiftProgram.fact,act in *;
       repeat rewrite ArithmeticEquality.rename_term_comp in out;exact out.
     * pose proof(previous i ltac:(lia))as out.
       destruct mode;unfold cell,CutSpine.act_term,ArithmeticOffsetShiftProgram.fact,act in *;
       repeat rewrite ArithmeticEquality.rename_term_comp in out;exact out.
Qed.
Print Assumptions take.
