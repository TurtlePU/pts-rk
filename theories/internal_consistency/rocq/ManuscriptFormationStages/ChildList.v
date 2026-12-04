(** The rule key is itself a pair. Splitting it gives a third unit of
    serialization length between the whole premise list and its parent. *)
From Stdlib Require Import List.
From SourceInduction Require SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticCallSyntax ArithmeticEquality
 ArithmeticDomainSyntax ArithmeticAdditionOrder ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation bin:=SourceLengths.binary_row.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Lemma inner_gap G W R tag regs bk lk ls mid(raw:derives G(model W R(Succ W)))
 (key:derives G(bin W R(pair tag regs)bk lk))(split:derives G(Eq(Succ(Add lk ls))mid)):
 derives G(Le(Succ(Succ ls))mid).
Proof.
 eapply(SourceLengths.split_pair G W R tag regs bk lk _ raw key).
 intros J f move bt lt br lr tagrow regrow lkey;cbn [rename_formula rename_term].
 pose proof(move _ split)as e;cbn [rename_formula rename_term]in e.
 apply(right_equality _ _ _ _ e),ArithmeticSuccessorDeductions.successor_monotone.
 pose(one:=ArithmeticEquality.transitivity _ _ _ _
   (ArithmeticSuccessorDeductions.left_successor J Zero(rn f ls))
   (ArithmeticEquality.successor _ _ _ (ArithmeticAdditionOrder.left_zero J(rn f ls)))).
 apply(left_equality _ _ _ _ one).
 apply ArithmeticAdditionOrder.monotone;[|apply reflexive].
 apply(right_equality _ _ _ _ lkey),ArithmeticSuccessorDeductions.successor_monotone,zero.
Qed.
Theorem child_list G W R j tag regs cs p L Z(raw:derives G(model W R(Succ W)))
 (parent:derives G(bin W R(pair j(pair(pair tag regs)cs))p L))
 (use:forall J f,mv G J f->forall b l,derives J(bin(rn f W)(rn f R)(rn f cs)b l)->
   derives J(Le(Succ(Succ(Succ l)))(rn f L))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(SourceLengths.split_pair G W R j(pair(pair tag regs)cs)p L Z raw parent).
 intros J f move bj lj bm lm jrow mid lparent.
 rewrite !ArithmeticCallSyntax.pair_rename in mid.
 pose proof(move _ raw)as src;rewrite model_rename in src.
 eapply(SourceLengths.split_pair J _ _ _ _ bm lm _ src mid).
 intros K g more bk lk bs ls key body lmid.
 rewrite ArithmeticCallSyntax.pair_rename in key.
 pose proof(more _ src)as raw';rewrite model_rename in raw'.
 pose(gap:=inner_gap _ _ _ _ _ _ _ _ _ raw' key lmid).
 pose proof(more _ (SourceLengths.right_gap _ _ _ _ lparent))as outer;cbn [rename_formula rename_term]in outer.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K (fun i=>g(f i)) (ArithmeticSourceStageSelection.compose _ _ _ _ _ move more) bs ls).
 - repeat rewrite ArithmeticEquality.rename_term_comp in body;exact body.
 - rewrite <-ArithmeticEquality.rename_term_comp;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact gap|exact outer].
Qed.
Print Assumptions child_list.
