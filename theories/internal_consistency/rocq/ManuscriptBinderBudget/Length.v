(** The eight stored registers of product equality supply eight further
    binary splits. Seven suffice in addition to the three at every rule. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTowerFixedIteration ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticTypedSourceApplicationRules ArithmeticDomainSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation bin:=SourceLengths.binary_row.
Local Abbreviation steps:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Lemma size n:forall G W R xs b l, n<=length xs->derives G(raw W R)->derives G(bin W R(codes xs)b l)->le G(steps n Zero)l.
Proof.
 induction n as [|n rec];intros G W R xs b l count M row;[apply zero|].
 destruct xs as [|x xs];[cbn in count;lia|].
 eapply(SourceLengths.split_pair G W R x(codes xs)b l _ M row);intros J f mf ba la bt lt left tail join.
 cbn [rename_formula];rewrite ArithmeticTowerFixedIteration.advance_rename.
 pose proof(mf _ M)as src;rewrite model_rename in src.
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in tail.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
   apply(rec J(rn f W)(rn f R)(map(rn f)xs)bt lt);[rewrite length_map;cbn in count;lia|exact src|exact tail]|].
 exact(SourceLengths.right_gap _ _ _ _ join).
Qed.
Lemma add_floor G n a t (floor:le G(steps n Zero)a):le G(steps n t)(Add a t).
Proof.
 assert(eq:derives G(Eq(Add(steps n Zero)t)(steps n t))).
 { clear floor;induction n;[apply ArithmeticAdditionOrder.left_zero|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor;exact IHn]. }
 eapply left_equality;[exact eq|apply ArithmeticAdditionOrder.monotone;[exact floor|apply reflexive]].
Qed.
Theorem child_list G W R j tag xs cs p L Z (count:7<=length xs)(src:derives G(raw W R))
 (parent:derives G(bin W R(pair_term j(pair_term(pair_term tag(codes xs))cs))p L))
 (use:forall J f,mv G J f->forall b l,derives J(bin(rn f W)(rn f R)(rn f cs)b l)->
    le J(steps 10 l)(rn f L)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(SourceLengths.split_pair G W R j(pair_term(pair_term tag(codes xs))cs)p L Z src parent).
 intros J f m bj lj bm lm jrow mid lparent. rewrite !ArithmeticCallSyntax.pair_rename in mid.
 pose proof(m _ src)as M;rewrite model_rename in M.
 eapply(SourceLengths.split_pair J _ _ _ _ bm lm _ M mid);intros K g v bk lk bs ls key body lmid.
 rewrite ArithmeticCallSyntax.pair_rename in key.
 pose proof(v _ M)as M';rewrite model_rename in M'.
 assert(kl:le K(steps 8 Zero)lk).
 { eapply(SourceLengths.split_pair K _ _ _ _ bk lk _ M' key);intros I h q bt lt br lr tagrow regrow lkey.
   cbn[rename_formula];rewrite ArithmeticTowerFixedIteration.advance_rename.
   pose proof(q _ M')as M0;rewrite model_rename in M0.
   rewrite !ArithmeticTypedSourceApplicationRules.codes_rename in regrow.
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply(size 7 _ _ _ (map(rn h)(map(rn g)(map(rn f)xs)))br lr)|exact(SourceLengths.right_gap _ _ _ _ lkey)].
   - rewrite !length_map;exact count.
   - exact M0.
   - exact regrow. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K (fun i=>g(f i))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m v)bs ls).
 - repeat rewrite ArithmeticEquality.rename_term_comp in body;exact body.
 - rewrite <-ArithmeticEquality.rename_term_comp.
   eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone|exact(v _ (SourceLengths.right_gap _ _ _ _ lparent))].
   eapply right_equality;[exact lmid|apply ArithmeticSuccessorDeductions.successor_monotone;exact(add_floor K 8 lk ls kl)].
Qed.
Print Assumptions child_list.
