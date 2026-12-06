(** On fixed input representatives the set-valued term graph is extensional
    and single-valued before taking the equinumerosity quotient. *)
From Hw Require Import Theories Syntax HSetoidSemantics HCardinalTermEvaluation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardTerms.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation unary := (RelativeCardTerms.unary B M).
Local Abbreviation binary := (RelativeCardTerms.binary B M).
Local Abbreviation value := (RelativeCardTerms.value B M).
Local Abbreviation tm := (hs_term_denote M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Lemma unary_move f a b c (eq:E a b) : unary f a c -> unary f b c.
Proof.
  pose (v:=fun i:nat=>match i with 0=>a|_=>c end).
  pose (w:=fun i:nat=>match i with 0=>b|_=>c end).
  intro row. apply (proj1 (RelativeCardTerms.unary_read B M w f (Var 0)(Var 1))).
  apply (proj1 (RelativeDomain.proper B M hm _ v w ltac:(intros [|i];[exact eq|apply refl]))).
  apply RelativeCardTerms.unary_read,row.
Qed.
Lemma binary_move f l r a b x y c (ax:E a x)(by_:E b y) :
  binary l r f a b c -> binary l r f x y c.
Proof.
  pose (v:=fun i:nat=>match i with 0=>l|1=>r|2=>a|3=>b|_=>c end).
  pose (w:=fun i:nat=>match i with 0=>l|1=>r|2=>x|3=>y|_=>c end).
  intro row. apply (proj1 (RelativeCardTerms.binary_read B M w (Var 0)(Var 1) f (Var 2)(Var 3)(Var 4))).
  apply (proj1 (RelativeDomain.proper B M hm _ v w ltac:(intros [|[|[|[|i]]]];first [apply refl|exact ax|exact by_]))).
  apply RelativeCardTerms.binary_read,row.
Qed.
Theorem unique l r t v : forall x y,value l r t v x -> value l r t v y -> E x y.
Proof.
  induction t as [i|c|f a ih|f a ih b jh];intros x y first second.
  - exact (RelativeHLogic.euclid B M hm (v i) x y first second).
  - apply RelativeCardSets.extensional;[exact hm|]. intro z;split;intros edge no;
      [exact (first z edge)|exact (second z edge)].
  - apply RelativeCardTerms.unary_value in first. apply RelativeCardTerms.unary_value in second.
    intro no. apply first. intros [u [au ux]]. apply second. intros [w [aw wy]].
    pose proof (unary_move f u w x (ih u w au aw) ux) as wx.
    apply (proj2 (RelativeCardSets.extensional B M hm x y));[|exact no].
    intro z;destruct f;split;intro hz;[apply (proj2 (wy z)),(proj1 (wx z)),hz|apply (proj2 (wx z)),(proj1 (wy z)),hz|apply (proj2 (wy z)),(proj1 (wx z)),hz|apply (proj2 (wx z)),(proj1 (wy z)),hz].
  - apply RelativeCardTerms.binary_value in first. apply RelativeCardTerms.binary_value in second.
    intro no. apply first. intros [u [w [au [bw fx]]]]. apply second. intros [i [j [ai [bj fy]]]].
    pose proof (binary_move f (tm v l)(tm v r) u w i j x (ih u i au ai)(jh w j bw bj) fx) as same.
    apply (proj2 (RelativeCardSets.extensional B M hm x y));[|exact no].
    intro z. exact (iff_trans (same z) (iff_sym (fy z))).
Qed.
Theorem in_core l r t v x (cl:core (tm v l)) (cr:core (tm v r)) (env:forall i,core (v i))
  (result:value l r t v x) : core x.
Proof.
  intro no. apply (RelativeCardTerms.total B M hm l r t v cl cr env). intros [y [cy other]].
  apply (RelativeCardCore.subset_core B M hm x y);[|exact cy|exact no].
  intros z zx. exact (proj1 (RelativeHLogic.mem_congr B M hm z z x y (refl z)
    (unique l r t v x y result other)) zx).
Qed.
End Objects.
Print Assumptions unique.
Print Assumptions in_core.
