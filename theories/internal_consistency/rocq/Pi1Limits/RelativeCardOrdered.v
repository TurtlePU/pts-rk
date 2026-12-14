(** Extensionality and coordinate cancellation for Kuratowski pairs in the relative model. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardPairs.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation pair := (RelativeCardPairs.pair B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Lemma pair_move a b p c d q (ea:E a c)(eb:E b d)(ep:E p q) : pair a b p -> pair c d q.
Proof.
 pose (v:=fun i:nat=>match i with 0=>a|1=>b|_=>p end).
 pose (w:=fun i:nat=>match i with 0=>c|1=>d|_=>q end).
 intro row. apply (proj1 (RelativeCardPairs.pair_read B M w (Var 0)(Var 1)(Var 2))).
 apply (proj1 (RelativeDomain.proper B M hm _ v w ltac:(intros [|[|i]];assumption))).
 apply RelativeCardPairs.pair_read,row.
Qed.
Lemma move a b p c d q (ea:E a c)(eb:E b d)(ep:E p q) : ordered a b p -> ordered c d q.
Proof.
 pose (v:=fun i:nat=>match i with 0=>a|1=>b|_=>p end).
 pose (w:=fun i:nat=>match i with 0=>c|1=>d|_=>q end).
 intro row. apply (proj1 (RelativeCardPairs.ordered_read B M w (Var 0)(Var 1)(Var 2))).
 apply (proj1 (RelativeDomain.proper B M hm _ v w ltac:(intros [|[|i]];assumption))).
 apply RelativeCardPairs.ordered_read,row.
Qed.
Lemma pair_unique a b p q (hp:pair a b p)(hq:pair a b q):E p q.
Proof. apply RelativeCardSets.extensional;[exact hm|intro x;exact(iff_trans (hp x)(iff_sym (hq x)))]. Qed.
Lemma unique a b p q (hp:ordered a b p)(hq:ordered a b q):E p q.
Proof.
 intro no. apply hp;intros [s [t [[ss tt] st]]]. apply hq;intros [u [v [[uu vv] uv]]].
 exact (pair_unique u v p q (pair_move s t p u v p (pair_unique a a s u ss uu)
 (pair_unique a b t v tt vv)(refl p) st) uv no).
Qed.
Lemma left a b p (h:pair a b p):R a p.
Proof. apply h,RelativeR.unit;left;apply refl. Qed.
Lemma right a b p (h:pair a b p):R b p.
Proof. apply h,RelativeR.unit;right;apply refl. Qed.
Lemma tail a b c p (ab:pair a b p)(ac:pair a c p):E b c.
Proof.
 intro no. apply (proj1(ac b)(right a b p ab)). intros [ba|bc];[|exact(bc no)].
 apply (proj1(ab c)(right a c p ac)). intros [ca|cb];
 [exact(trans b a c ba (sym c a ca) no)|exact(sym c b cb no)].
Qed.
Theorem coordinates a b c d p (first:ordered a b p)(second:ordered c d p):E a c /\ E b d.
Proof.
 assert (parts:forall s t u v, pair a a s -> pair a b t -> pair s t p ->
  pair c c u -> pair c d v -> pair u v p -> E a c /\ E b d).
 { intros s t u v ss tt st uu vv uv. assert(ac:E a c).
   { intro no. apply (proj1(uv s)(left s t p st)). intros [su|sv].
     - pose proof (proj1(RelativeHLogic.mem_congr B M hm a a s u (refl a) su)(left a a s ss)) as au.
       apply (proj1(uu a)au);intros [h|h];exact(h no).
     - pose proof (proj2(RelativeHLogic.mem_congr B M hm c c s v (refl c) sv)(left c d v vv)) as cs.
       apply (proj1(ss c)cs);intros [h|h];exact(sym c a h no). }
   split;[exact ac|].
   pose proof (pair_unique c c s u (pair_move a a s c c s ac ac (refl s) ss) uu) as su.
   pose proof (tail s t v p st (pair_move u v p s v p (sym s u su)(refl v)(refl p) uv)) as tv.
   exact (tail a b d t tt (pair_move c d v a d t (sym a c ac)(refl d)(sym t v tv) vv)). }
 split;intro no;apply first;intros [s [t [[ss tt] st]]];apply second;intros [u [v [[uu vv] uv]]];
 destruct (parts s t u v ss tt st uu vv uv) as [ac bd];[exact(ac no)|exact(bd no)].
Qed.
End Objects.
Print Assumptions coordinates.
