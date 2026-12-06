(** Definable relative bijections are realized by actual H Separation on a rectangle. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidCardinalRelations HSetoidDefinableGraphs.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardCore
 RelativeCardPairs RelativeCardTables RelativeCardIdentity RelativeCardZero RelativeCardOrdered.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation edge := (RelativeCardIdentity.edge B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation equivalent := (RelativeCardZero.equivalent B M).
Definition relation p v x y := reads (hs_extend M x (hs_extend M y v)) p.
Definition definable (P:X->X->Prop) := exists p v,formula_wf TH p=true /\ forall x y, relation p v x y <-> P x y.
Record iso a b (P:X->X->Prop) : Prop := {
 forth:forall x,R x a -> J(exists y,R y b /\ P x y);
 back:forall y,R y b -> J(exists x,R x a /\ P x y);
 single:forall x y z,R x a -> R y b -> R z b -> P x y -> P x z -> E y z;
 cancel:forall x y z,R x a -> R y a -> R z b -> P x z -> P y z -> E x y }.
Lemma proper P (df:definable P) x y u v (xu:E x u)(yv:E y v):P x y -> P u v.
Proof.
 destruct df as [p [env [_ spec]]]. intro pr. apply (proj1(spec u v)).
 apply (proj1(RelativeDomain.proper B M hm p (hs_extend M x (hs_extend M y env)) (hs_extend M u (hs_extend M v env)) ltac:(intros [|[|i]];cbn [hs_extend];first [exact xu|exact yv|apply refl]))).
 apply (proj2(spec x y)),pr.
Qed.
Definition entry a b P t := J(exists x y,R x a /\ R y b /\ P x y /\ ordered x y t).
Lemma graph_def a b P (df:definable P):RelativeCardSets.definable B M (entry a b P).
Proof.
 destruct df as [p [v [wf spec]]].
 exists (hcs_definable_graph_template p),(hs_extend M a (hs_extend M b v)).
 split;[apply hcs_definable_graph_language,wf|]. intro t.
 unfold hcs_definable_graph_template,entry. rewrite RelativeHLogic.existential.
 assert (align:forall x y,reads (hs_extend M y (hs_extend M x (hs_extend M t
 (hs_extend M a (hs_extend M b v))))) (ren hcs_graph_ren p) <-> P x y).
 { intros x y. rewrite RelativeCardSets.renamed,<-spec. unfold relation.
   apply RelativeRecovery.interpret_ext;intros [|[|i]];reflexivity. }
 split;intros h no;apply h.
 - intros [x xs]. apply RelativeHLogic.conjunction in xs as [xa rest]. apply RelativeHLogic.existential in rest.
   apply rest;intros [y ys]. rewrite !RelativeHLogic.conjunction,align,RelativeCardPairs.ordered_read in ys.
   apply no;exists x,y;tauto.
 - intros [x [y [xa [yb [xy pairs]]]]]. apply no;exists x;apply RelativeHLogic.conjunction;split;[exact xa|].
   apply RelativeHLogic.existential,RelativeR.unit;exists y. rewrite !RelativeHLogic.conjunction,align,RelativeCardPairs.ordered_read. auto.
Qed.
Lemma graph a b P (ca:core a)(cb:core b)(df:definable P):
 J(exists f,forall t,R t f <-> entry a b P t).
Proof.
 intro no. apply (RelativeCardTables.product B M hm a b ca cb). intros [d [cd spec]].
 apply (RelativeCardCore.comprehension B M hm d _ cd (graph_def a b P df)). intros [f [_ cut]].
 apply no;exists f;intro t;rewrite cut;split;[tauto|]. intro v;split;[|exact v].
 apply spec;intro deny;apply v;intros [x [y [xa [yb [_ op]]]]];apply deny;exists x,y;auto.
Qed.
Lemma decoded a b P f (ca:core a)(cb:core b)(df:definable P)
 (spec:forall t,R t f <-> entry a b P t) x y :
 edge f x y <-> R x a /\ R y b /\ P x y.
Proof.
 destruct df as [p [v [wf read]]]. assert(df:definable P) by (exists p,v;auto).
 split.
 - intro hit. assert(parts:J(R x a /\ R y b /\ P x y)).
   { intro deny. apply hit;intros [t [tf xy]]. apply (proj1(spec t)tf).
     intros [u [w [ua [wb [uw op]]]]]. destruct (RelativeCardOrdered.coordinates B M hm u w x y t op xy) as [ux wy].
     apply deny;split;[exact(proj1(RelativeHLogic.mem_congr B M hm u x a a ux (refl a)) ua)|].
     split;[exact(proj1(RelativeHLogic.mem_congr B M hm w y b b wy (refl b)) wb)|exact(proper P df u w x y ux wy uw)]. }
   split;[intro no;apply parts;intros [h _];exact(h no)|]. split;[intro no;apply parts;intros [_ [h _]];exact(h no)|].
   apply (proj1(read x y)),RelativeHLogic.stable. intro no;apply parts;intros [_ [_ h]]. apply no,(proj2(read x y)),h.
 - intros [xa [yb xy]] no. apply (RelativeCardPairs.ordered_exists B M hm x y
   (RelativeCardCore.member_core B M hm x a xa ca)(RelativeCardCore.member_core B M hm y b yb cb)).
   intros [t [_ op]]. apply no;exists t;split;[|exact op]. apply spec,RelativeR.unit;exists x,y;auto.
Qed.
Theorem realize a b P (ca:core a)(cb:core b)(df:definable P)(map:iso a b P):equivalent a b.
Proof.
 unfold RelativeCardZero.equivalent,hcs_equinumerous_template. apply RelativeHLogic.existential.
 intro no. apply (graph a b P ca cb df). intros [f spec]. apply no;exists f.
 pose proof (decoded a b P f ca cb df spec) as get.
 destruct map as [forward backward fun1 inj].
 unfold hcs_bijection_template,hcs_function_template. rewrite !RelativeHLogic.conjunction.
 split;[split|].
 - intros t tf. apply RelativeHLogic.existential;intro deny;apply (proj1(spec t)tf).
   intros [x [y [xa [yb [_ op]]]]]. apply deny;exists x;apply RelativeHLogic.conjunction;split;[exact xa|].
   apply RelativeHLogic.existential,RelativeR.unit;exists y;apply RelativeHLogic.conjunction;split;[exact yb|apply RelativeCardPairs.ordered_read,op].
 - split.
   + intros x xa. apply RelativeHLogic.existential;intro deny;apply (forward x xa);intros [y [yb xy]].
     apply deny;exists y;apply RelativeHLogic.conjunction;split;[exact yb|apply RelativeCardIdentity.edge_read,get;auto].
   + intros x y z both. apply RelativeHLogic.conjunction in both as [one two].
     apply RelativeCardIdentity.edge_read in one,two. apply get in one,two.
     destruct one as [xa [yb xy]],two as [_ [zb xz]]. exact(fun1 x y z xa yb zb xy xz).
 - split.
   + intros x y z both. apply RelativeHLogic.conjunction in both as [one two].
     apply RelativeCardIdentity.edge_read in one,two. apply get in one,two.
     destruct one as [xa [zb xz]],two as [ya [_ yz]]. exact(inj x y z xa ya zb xz yz).
   + intros y yb. apply RelativeHLogic.existential;intro deny;apply (backward y yb);intros [x [xa xy]].
     apply deny;exists x;apply RelativeHLogic.conjunction;split;[exact xa|apply RelativeCardIdentity.edge_read,get;auto].
Qed.
Theorem read a b (eq:equivalent a b): J(exists f,iso a b (edge f)).
Proof.
 unfold RelativeCardZero.equivalent,hcs_equinumerous_template in eq. apply RelativeHLogic.existential in eq.
 intro no;apply eq;intros [f pr]. unfold hcs_bijection_template,hcs_function_template in pr.
 rewrite !RelativeHLogic.conjunction in pr. destruct pr as [[_ [ft fu]] [fi fs]].
 apply no;exists f;constructor.
 - intros x xa deny. specialize (ft x xa). apply RelativeHLogic.existential in ft. apply ft;intros [y row].
   apply deny;exists y. now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read in row.
 - intros y yb deny. specialize (fs y yb). apply RelativeHLogic.existential in fs. apply fs;intros [x row].
   apply deny;exists x. now rewrite RelativeHLogic.conjunction,RelativeCardIdentity.edge_read in row.
 - intros x y z _ _ _ xy xz. apply (fu x y z),RelativeHLogic.conjunction;split;apply RelativeCardIdentity.edge_read;assumption.
 - intros x y z _ _ _ xz yz. apply (fi x y z),RelativeHLogic.conjunction;split;apply RelativeCardIdentity.edge_read;assumption.
Qed.
End Objects.
Print Assumptions realize.
Print Assumptions read.
