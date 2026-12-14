(** Length credit from the actual judgment, rule key and child-list serializations. *)
From Stdlib Require Import Arith.PeanoNat.

From SourceInduction Require Import SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTreeCodes ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticBottomBinarySize ArithmeticSourceWindowBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation rn:=rename_term.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation bin:=SourceLengths.binary_row.
Lemma advance_mono k G x y (le:derives G(Le x y)):derives G(Le(adv k x)(adv k y)).
Proof. induction k;[exact le|apply ArithmeticSuccessorDeductions.successor_monotone,IHk]. Qed.
Lemma past_left k G a b l (floor:derives G(Le(ArithmeticTreeCodes.numeral k)a))
 (eq:derives G(Eq(Succ(Add a b))l)):derives G(Le(adv(S k)b)l).
Proof.
 apply(right_equality _ _ _ _ eq),ArithmeticSuccessorDeductions.successor_monotone.
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.monotone;[exact floor|apply reflexive].
Qed.
Theorem child_list G W R j tag regs cs p L Z (raw:derives G(model W R(Succ W)))
 (parent:derives G(bin W R(pair j(pair(pair tag regs)cs))p L))
 (use:forall J f,extends G J f->forall b l,derives J(bin(rn f W)(rn f R)(rn f cs)b l)->
   derives J(Le(adv 21 l)(rn f L))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(SourceLengths.split_pair G W R j(pair(pair tag regs)cs)p L Z raw parent).
 intros J f m bj lj bm lm jrow mid parent_length. rewrite !ArithmeticCallSyntax.pair_rename in mid.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose(jmin:=and_left _ _ _(ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ src jrow)).
 pose(outer:=past_left 6 _ _ _ _ jmin parent_length).
 eapply(SourceLengths.split_pair J _ _ _ _ bm lm _ src mid).
 intros K g more bk lk bs ls key body mid_length. rewrite ArithmeticCallSyntax.pair_rename in key.
 pose proof(more _ src)as raw';rewrite model_rename in raw'.
 (* The third pair inversion is the Node/field/field case of all_patterns. *)
 pose(pat:=ArithmeticBottomBinarySize.pair (ArithmeticBottomBinarySize.field(rn g(rn f tag)))
    (ArithmeticBottomBinarySize.field(rn g(rn f regs)))).
 pose(kmin:=ArithmeticBottomBinarySize.all_patterns _ pat eq_refl K _ _ bk lk raw' key).
 pose(inner:=past_left 13 K lk ls _ kmin mid_length).
 pose proof(more _ outer)as joined;cbn [rename_formula]in joined;rewrite ArithmeticTowerFixedIteration.advance_rename in joined.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K (fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)bs ls).
 - repeat rewrite ArithmeticEquality.rename_term_comp in body;exact body.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact(transitive _ _ _ _ (advance_mono 7 _ _ _ inner) joined).
Qed.
Lemma compose i j t:adv(i+j)t=adv i(adv j t).
Proof. induction i;cbn;congruence. Qed.
Theorem blocks k G start l L (gap:derives G(Le(adv k l)L)):
 derives G(Le(adv(814*k)(SourceLengths.index 814 start l))(SourceLengths.index 814 start L)).
Proof.
 eapply transitive;[|exact(SourceLengths.index_mono 814 G start _ _ gap)].
 clear gap L;induction k.
 - apply reflexive.
 - rewrite Nat.mul_succ_r,Nat.add_comm,compose.
   eapply transitive;[exact(advance_mono 814 _ _ _ IHk)|].
   apply SourceLengths.block_room,reflexive.
Qed.
Print Assumptions child_list.
Print Assumptions blocks.
