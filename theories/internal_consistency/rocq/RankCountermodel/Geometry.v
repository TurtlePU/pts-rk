From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Language Certificates Selector.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Arithmetic Standard Readback.
From RankCountermodel Require Import Split.
From RankCountermodel Require Cofinal.
Import FirstOrder FunctionalSyntax.
Module L := Uniform.Language.
Local Abbreviation tower := FiniteCodes.tower.

Definition sound N := forall v, holds N v Certificates.level_template ->
 pi N (v 1)=tower(S(pi N(v 0))).
Definition realizes N := forall v i, i<N -> v 0=canonical i ->
 v 1=canonical(tower(S i)) -> holds N v Certificates.level_template.
Definition regs a b := L.set (L.set (L.set (fun _=>canonical 0) 0 a) 11 a) 1 b.
Definition level N a b := holds N (regs a b) Certificates.level_template.
Lemma literal_level N {n} rho (a b:term n) :
 sat N rho (Selector.level a b) <-> level N (eval N rho a)(eval N rho b).
Proof.
 unfold Selector.level,level. apply expansion.
 intros i. unfold regs,Selector.valuation,L.set,L.empty.
 destruct(i=?1),(i=?11),(i=?0);reflexivity.
Qed.
Definition raw_band N x h := leq N h (next N h) /\
 ((x=canonical 0 /\ h=canonical 0) \/ exists i lo,level N i lo /\
 level N (next N i)(next N h) /\ leq N lo x /\ leq N x h).
Lemma literal_band N {n} rho (x h:term n) :
 sat N rho(Graphs.band x h) <-> raw_band N (eval N rho x)(eval N rho h).
Proof.
 unfold Graphs.band,raw_band. cbn [sat eval]. split.
 - intros [ord [zero|[i [lo [one [two [low hi]]]]]]];split;auto;right.
   exists i,lo. rewrite literal_level in one,two. cbn [eval fin_match] in one,two,low,hi.
   repeat rewrite lift in two;repeat rewrite lift in low;repeat rewrite lift in hi. exact (conj one (conj two (conj low hi))).
 - intros [ord [zero|[i [lo [one [two [low hi]]]]]]];split;auto;right.
   exists i,lo. split;[rewrite literal_level;exact one|].
   split;[rewrite literal_level;cbn [eval fin_match];repeat rewrite lift;exact two|]. cbn [eval fin_match];repeat rewrite lift;auto.
Qed.

Lemma band_sound N (Snd:sound N) x h :
 raw_band N x h -> Standard.band(pi N x)(pi N h).
Proof.
 intros [_ [[-> ->]|[i [lo [one [two [low hi]]]]]]].
 - exists 0;cbn;lia.
 - apply Snd in one,two.
   change (pi N lo=tower(S(pi N i))) in one.
   change (S(pi N h)=tower(S(S(pi N i)))) in two.
   exists (S(pi N i));unfold leq in low,hi;lia.
Qed.
Lemma band_build N (R:realizes N) j x h
 (height:S j<N)(lo:tower(S j)<=pi N x)(hi:pi N x<=pi N h)
 (top:S(pi N h)=tower(S(S j))) : raw_band N x h.
Proof.
 split;[apply Nat.le_succ_diag_r|right].
 exists (canonical j),(canonical(tower(S j))).
 split;[apply (R _ j);[lia|reflexivity|reflexivity]|].
 split;[apply (R _ (S j));[exact height|reflexivity|cbn [regs L.set];unfold next;now rewrite top]|].
 auto.
Qed.
Lemma canonical_fiber N x h (away:h<>N) (eqn:pi N x=h) : x=canonical h.
Proof. destruct x as [i|];cbn in eqn;[now subst h|contradiction (away (eq_sym eqn))]. Qed.

Definition inside N b x := leq N x b /\ x<>b.
Definition cell N b x h := inside N b h /\ raw_band N x h /\ raw_band N h h.
Definition selected N b x h := cell N b x h /\
 (forall k,cell N b x k -> k=h) /\ (forall k,cell N b h k -> k=h).
Definition row N b x h := inside N b x /\
 (selected N b x h \/ (x=h /\ ~exists k, selected N b x k)).
Definition admitted N b x h := row N b x h /\ row N b h h.

Lemma literal_cell N {n} rho (b x h:term n):
 sat N rho (Graphs.self_band (Carrier.segment b) x h) <->
 cell N(eval N rho b)(eval N rho x)(eval N rho h).
Proof. unfold cell,Graphs.self_band. cbn [sat]. now rewrite !literal_band. Qed.
Lemma literal_only N {n} rho (b x h:term n):
 sat N rho (Graphs.only_band (Carrier.segment b) x h) <->
 forall k,cell N(eval N rho b)(eval N rho x)k -> k=eval N rho h.
Proof.
 unfold Graphs.only_band. cbn [sat Carrier.lift]. split;intros one k;specialize(one k);
 rewrite literal_cell in *;cbn [eval fin_match] in *;now rewrite !lift in *.
Qed.
Lemma literal_selected N {n} rho (b x h:term n):
 sat N rho (Graphs.selected_band (Carrier.segment b) x h) <->
 selected N(eval N rho b)(eval N rho x)(eval N rho h).
Proof. unfold Graphs.selected_band,selected;cbn [sat]. now rewrite !literal_cell,!literal_only. Qed.
Lemma literal_any N {n} rho (b x:term n):
 sat N rho (Graphs.any_band (Carrier.segment b) x) <->
 exists k,selected N(eval N rho b)(eval N rho x)k.
Proof. unfold Graphs.any_band;cbn [sat Carrier.lift];split;intros [k H];exists k;
 rewrite literal_selected in *;cbn [eval fin_match] in *;now rewrite !lift in *. Qed.
Lemma literal_row N {n} rho (b x h:term n):
 sat N rho (Graphs.row (Carrier.segment b) x h) <->
 row N(eval N rho b)(eval N rho x)(eval N rho h).
Proof. unfold row,Graphs.row;cbn [sat neg];rewrite literal_selected,literal_any;reflexivity. Qed.
Theorem literal_admitted N {n} rho (b x h:term n):
 sat N rho (Graphs.admitted (Carrier.segment b) x h) <->
 admitted N(eval N rho b)(eval N rho x)(eval N rho h).
Proof. unfold admitted,Graphs.admitted;cbn [sat];now rewrite !literal_row. Qed.
