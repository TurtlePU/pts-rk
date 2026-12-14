From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax HSetSemantics HSetoidSemantics HFiniteMarginSemantics HInterpretation
 FullNATInterpretation RelationalInterpretation.
From AppendixA Require FiniteModel FiniteCodes.
From CutTransfer Require Ground Transfer.
From FiniteReflection Require Diagram.
From EqualityPatterns Require Import Patterns Ordinals FiniteTruth.
Unset Implicit Arguments.
Module F := FiniteModel.

Lemma matrix_at k m xs (v:hs_valuation(F.model k)) p
 (same:forall i,F.val k(v i)=FiniteCodes.ordinal(nth i xs 0)) :
 hs_formula_denote (F.model k) v (full_nat_translation m(code p)) <-> test xs p=true.
Proof.
 induction p as [i j|p ih|p ih q iq].
 - change(v i=v j <-> Nat.eqb(nth i xs 0)(nth j xs 0)=true);rewrite Nat.eqb_eq;split.
   + intro e;apply ordinal_inj;rewrite <-!same;now rewrite e.
   + intro e;apply F.ext;rewrite !same,e;reflexivity.
 - change ((~hs_formula_denote _ v(full_nat_translation m(code p))) <-> negb(test xs p)=true).
   rewrite ih;destruct(test xs p);cbn;intuition discriminate.
 - change ((hs_formula_denote _ v(full_nat_translation m(code p)) ->hs_formula_denote _ v(full_nat_translation m(code q)))
    <-> (negb(test xs p)||test xs q)%bool=true).
   rewrite ih,iq;destruct(test xs p),(test xs q);cbn;intuition discriminate.
Qed.

Lemma open_prefix k m q n : forall (base tuple:hs_valuation(F.model k)),
 (forall i,tuple(n+i)=base i) ->
 (forall i,i<n->forall env,env 0=tuple i->hs_formula_denote(F.model k)env(h_nat_minus_template m)) ->
 hs_formula_denote(F.model k)base(full_nat_translation m(hfm_prefix n q)) ->
 hs_formula_denote(F.model k)tuple(full_nat_translation m q).
Proof.
 induction n as [|n ih];intros base tuple tail domain all.
 - exact (proj1 (hs_formula_denote_ext (F.model k) base tuple (full_nat_translation m q)
     ltac:(intro i;symmetry;exact(tail i))) all).
 - apply (ih (hs_extend (F.model k)(tuple n)base) tuple).
   + intros [|i];cbn;[now rewrite Nat.add_0_r|rewrite Nat.add_succ_r;apply(tail i)].
   + intros i small;apply domain;lia.
   + apply (all(tuple n));apply (domain n);[lia|reflexivity].
Qed.
Theorem counterexample m xs p (sc:scope (length xs) p) (bad:test xs p=false) :
 ~Diagram.T.den (Ground.largest xs + m) 0 (full_nat_translation m(Ground.sentence xs(code p))).
Proof.
 set(k:=Ground.largest xs + m).
 assert (fit:forall i,nth i xs 0<=k) by (intro i;unfold k;pose proof(Ground.fits xs i);lia).
 pose (tuple:=fun i=>F.ordinal_element k (nth i xs 0)(fit i)).
 intro den.
 assert (at_zero:hs_formula_denote(F.model k)(fun _=>F.base k)(full_nat_translation m(Ground.sentence xs(code p)))).
 { assert (closed:scoped 0(full_nat_translation m(Ground.sentence xs(code p)))=true).
   { apply full_nat_translation_scoped;unfold Ground.sentence;rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;exact sc. }
   exact(proj1(hfm_h_ext_scoped _ _ 0 _ _ closed ltac:(intros;lia))den). }
 assert (row:hs_formula_denote(F.model k)tuple(full_nat_translation m(code p))).
 { apply(open_prefix k m(code p)(length xs)(fun _=>F.base k)tuple);[| |exact at_zero].
   - intro i;apply F.ext;change(FiniteCodes.ordinal(nth(length xs+i)xs 0)=0);rewrite nth_overflow by lia;reflexivity.
   - intros i small env eq;apply(ordinal_in_domain k m env (nth i xs 0)(fit i));[unfold k;pose proof(Ground.fits xs i);lia|exact eq]. }
 apply (matrix_at k m xs tuple p ltac:(intro;reflexivity)) in row;congruence.
Qed.
Print Assumptions counterexample.
