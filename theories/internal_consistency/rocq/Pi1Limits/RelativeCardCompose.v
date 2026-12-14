(** The inverse graph and restricted relational composite are separated in H. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms RelativeCardValues RelativeCardZero
 RelativeCardIdentity RelativeCardOrdered RelativeCardMaps RelativeCardInduction.
Import ListNotations.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation df := (RelativeCardMaps.definable B M).
Local Abbreviation iso := (RelativeCardMaps.iso B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation trans := (RelativeDomain.trans B M hm).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation tm := (hs_term_denote M).

Lemma edge_def f : df (edge f).
Proof. exists (hcs_edge_formula (Var 2)(Var 0)(Var 1)),(fun _=>f);split;[reflexivity|intros x y;apply RelativeCardIdentity.edge_read]. Qed.
Lemma edge_move f x y u v : E x u -> E y v -> edge f x y -> edge f u v.
Proof. exact(RelativeCardMaps.proper B M hm _ (edge_def f) x y u v). Qed.
Definition flip (P:X->X->Prop) x y := P y x.
Lemma flip_def P (def:df P) : df (flip P).
Proof.
 destruct def as [p [v [wf spec]]].
 exists (ren (fun n=>match n with 0=>1|1=>0|n=>n end) p),v. split;[now rewrite formula_wf_ren|].
 intros x y. unfold RelativeCardMaps.relation,flip. rewrite RelativeCardSets.renamed,<-spec.
 apply RelativeRecovery.interpret_ext;intros [|[|i]];reflexivity.
Qed.
Lemma flip_iso a b P (m:iso a b P):iso b a (flip P).
Proof. destruct m as [ft fb fu fi];constructor;unfold flip;[exact fb|exact ft|intros x y z hx hy hz;exact(fi y z x hy hz hx)|intros x y z hx hy hz;exact(fu z x y hz hx hy)]. Qed.
Theorem inverse a b (ca:core a)(cb:core b)(e:eqc a b):eqc b a.
Proof.
 apply RelativeHLogic.stable. intro no. apply (RelativeCardMaps.read B M a b e).
 intros [f h]. apply no,(RelativeCardMaps.realize B M hm b a (flip(edge f)) cb ca (flip_def _ (edge_def f)) (flip_iso a b _ h)).
Qed.
Definition through b (P Q:X->X->Prop) x z := J(exists y,R y b /\ P x y /\ Q y z).
Lemma through_def b f g : df (through b (edge f)(edge g)).
Proof.
 exists (Ex (And (mem (Var 0)(Var 3)) (And (hcs_edge_formula (Var 4)(Var 1)(Var 0))
   (hcs_edge_formula (Var 5)(Var 0)(Var 2))))),(fun i=>match i with 0=>b|1=>f|_=>g end).
 split;[reflexivity|]. intros x z. unfold RelativeCardMaps.relation,through. rewrite RelativeHLogic.existential.
 apply RelativeR.congr;split;intros [y row];exists y;
 [now rewrite !RelativeHLogic.conjunction,!RelativeCardIdentity.edge_read in row|
 now rewrite !RelativeHLogic.conjunction,!RelativeCardIdentity.edge_read].
Qed.
Theorem compose a b c (ca:core a)(cc:core c)(ab:eqc a b)(bc:eqc b c):eqc a c.
Proof.
 apply RelativeHLogic.stable;intro no. apply (RelativeCardMaps.read B M a b ab);intros [f [ft fb fu fi]].
 apply (RelativeCardMaps.read B M b c bc);intros [g [gt gb gu gi]].
 apply no,(RelativeCardMaps.realize B M hm a c _ ca cc (through_def b f g));constructor.
 - intros x xa deny;apply (ft x xa);intros [y [yb xy]];apply (gt y yb);intros [z [zc yz]].
   apply deny;exists z;split;[exact zc|apply RelativeR.unit;exists y;auto].
 - intros z zc deny;apply (gb z zc);intros [y [yb yz]];apply (fb y yb);intros [x [xa xy]].
   apply deny;exists x;split;[exact xa|apply RelativeR.unit;exists y;auto].
 - intros x y z xa yc zc ls rs deny. apply ls;intros [i [ib [xi iy]]];apply rs;intros [j [jb [xj jz]]].
   exact(gu j y z jb yc zc (edge_move g i y j y (fu x i j xa ib jb xi xj)(refl y) iy) jz deny).
 - intros x y z xa ya zc ls rs deny. apply ls;intros [i [ib [xi iz]]];apply rs;intros [j [jb [yj jz]]].
   exact(fi x y j xa ya jb (edge_move f x i x j (refl x)(gi i j z ib jb zc iz jz) xi) yj deny).
Qed.
Theorem copy l a p (cl:core l)(ca:core a)(cp:core p)
 (members:forall t,R t p <-> J(exists x,R x a /\ ordered x l t)):eqc p a.
Proof.
 assert(def:df (fun x y=>ordered y l x)).
 { exists (h_opair_formula (Var 1)(Var 2)(Var 0)),(fun _=>l). split;[reflexivity|intros x y;apply RelativeCardPairs.ordered_read]. }
 apply (RelativeCardMaps.realize B M hm p a _ cp ca def). constructor.
 - intros x hx. exact (proj1(members x)hx).
 - intros y hy deny. apply (RelativeCardPairs.ordered_exists B M hm y l (RelativeCardCore.member_core B M hm y a hy ca) cl).
   intros [t [_ pair]]. apply deny;exists t;split;[apply members,RelativeR.unit;exists y;auto|exact pair].
 - intros x y z _ _ _ l1 l2. exact(proj1(RelativeCardOrdered.coordinates B M hm y l z l x l1 l2)).
 - intros x y z _ _ _ l1 l2. exact(RelativeCardOrdered.unique B M hm z l x y l1 l2).
Qed.
Theorem add_zero l u a v (cl:core(tm v l))(cu:core(tm v u))(env:forall i,core(v i)):
 reads v (hcf_translate l u (Eq (add a zero) a)).
Proof.
 apply RelativeCardZero.expression. intro no.
 apply (RelativeCardTerms.total B M hm l u (add a zero) v cl cu env). intros [p [cp result]].
 apply (proj1(RelativeCardTerms.binary_value B M l u 0 a zero v p)result).
 intros [x [e [ax [empty plus]]]]. apply no;exists p,x;split;[exact result|]. split;[exact ax|].
 apply RelativeCardZero.equiv_read,(copy (tm v l) x p cl (RelativeCardValues.in_core B M hm l u a v x cl cu env ax) cp).
 intro t;split.
 - intros row deny. apply (proj1(plus t)row). intros [left|[y [ye _]]];[apply deny,left|exact(empty y ye)].
 - intros hit. apply plus;intro deny;apply hit;intro left;apply deny;now left.
Qed.
End Objects.
Print Assumptions add_zero.
Print Assumptions compose.
