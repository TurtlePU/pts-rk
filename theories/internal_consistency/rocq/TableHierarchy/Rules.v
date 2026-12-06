From Stdlib Require Import List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language GroundLogic.
From UniformTarget Require Cut.
From TableHierarchy Require Import Check Sequent Language.
Import ListNotations FirstOrder FunctionalSyntax.
Definition small i := Le (obj i) top.
Definition says H p := seq H (expand p).
Definition fit H i := seq H (small i).
Fixpoint rename i j p := let f:=replace_var i j in match p with
 | bit c x y z =>bit c (f x)(f y)(f z)|same x y=>same(f x)(f y)|bottom=>bottom
 | both a b=>both(rename i j a)(rename i j b)|arr a b=>arr(rename i j a)(rename i j b)
 | every k a=>every k(if k=?i then a else rename i j a)
 | some_ k a=>some_ k(if k=?i then a else rename i j a) end.
Definition consent i j p := safe (20+i)(20+j)(expand p)=true.
Definition agrees i j p := Sequent.sub (20+i)(20+j)(expand p)=expand(rename i j p).
Lemma read H i j p (known:says H(every i p)) (paid:fit H j) (ok:consent i j p) (e:agrees i j p) :
 says H (rename i j p).
Proof. unfold says. rewrite <-e. apply (mp H (small j));[|exact paid].
 pose proof(allE H (20+i)(20+j) (Arr(small i)(expand p))) as use.
 assert(E:Sequent.sub (20+i)(20+j)(small i)=small j).
 { cbn [Sequent.sub small obj top et]. unfold replace_var;rewrite Nat.eqb_refl. reflexivity. }
 rewrite <-E. apply use;[exact ok|exact known]. Qed.
Lemma write H i j p (known:says H(rename i j p)) (paid:fit H j) (ok:consent i j p) (e:agrees i j p) :
 says H(some_ i p).
Proof. apply (exI _ (20+i)(20+j));[exact ok|]. cbn [Sequent.sub]. apply pair.
 - change (seq H (Sequent.sub (20+i)(20+j)(small i))). cbn [Sequent.sub small obj top et]. unfold replace_var;rewrite Nat.eqb_refl;apply paid.
 - now rewrite e. Qed.
Lemma open_some H i j p q (known:says H(some_ i p))
 (freshH:fresh(20+j)(expand q::H)) (freshP:Cut.free (20+j)(Both(small i)(expand p))=false)
 (ok:consent i j p) (e:agrees i j p)
 (use:says (expand(rename i j p)::small j::H) q) : says H q.
Proof. apply (exE _ (20+i)(20+j)(Both(small i)(expand p)));[assumption|assumption|exact ok|exact known|].
 cbn [Sequent.sub]. rewrite e. assert(E:Sequent.sub (20+i)(20+j)(small i)=small j).
 { cbn [Sequent.sub small obj top et];unfold replace_var;rewrite Nat.eqb_refl;reflexivity. }
 rewrite E. intros n v;cbn [map fm]. eapply implication_elim;[|eapply conjunction_right,here_rule].
 eapply implication_elim;[|eapply conjunction_left,here_rule].
 eapply under;apply implication_intro,implication_intro.
 eapply weakening;[exact(use n v)|]. cbn;intros z [<-|[<-|h]];auto.
Qed.
Lemma intro_all H i p (freshH:fresh (20+i) H) (use:says (small i::H) p) : says H (every i p).
Proof. apply allI;[exact freshH|apply impI,use]. Qed.
Lemma hpair H p q (a:says H p)(b:says H q) : says H (conjH p q).
Proof. intros n v;apply implication_intro. eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,a]|apply under,b]. Qed.
Lemma hleft H p q (a:says H (conjH p q)) : says H p.
Proof. intros n v;apply classical,implication_intro. eapply implication_elim;[apply under,a|].
 apply implication_intro,implication_intro. eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma hright H p q (a:says H (conjH p q)) : says H q.
Proof. intros n v;apply classical,implication_intro. eapply implication_elim;[apply under,a|].
 apply implication_intro,under,here_rule. Qed.
Lemma replace_member H i j k (eq:says H(same j k)) (old:says H(mem i j)) : says H(mem i k).
Proof. intros n v.
 pose proof (replace_name (map(fm v)H) v 8 (Certificates.row (V 1)(V 2)(obj i)(V 8))
  (v(20+j))(v(20+k)) (eq n v)) as transport. exact (transport (old n v)). Qed.
Lemma assume_imp H p q : says (expand p::H) q -> says H(arr p q).
Proof. apply impI. Qed.
Lemma apply_imp H p q : says H(arr p q) -> says H p -> says H q.
Proof. apply mp. Qed.
Lemma contra H p : says (expand(no p)::H) bottom -> says H p.
Proof. apply dne. Qed.
Lemma cut H p q (a:says H p) (b:says(expand p::H)q) : says H q.
Proof. apply (apply_imp H p q); [apply assume_imp,b|exact a]. Qed.

Ltac member := first [left;reflexivity|right;member].
Ltac projection H P actual := first
 [ unify P actual; apply hyp;member
 | let head:=eval hnf in actual in lazymatch head with
   | Both ?a ?b => first [eapply (leftp H a b); apply hyp;member | eapply (rightp H a b);apply hyp;member] end ].
Ltac from_list H P xs := let spine:=eval hnf in xs in lazymatch spine with
 | ?a::?tail=>first [solve [projection H P a]|from_list H P tail]
 | _=>fail 1 "no such physical assumption" end.
Ltac from_context := unfold says,fit; match goal with |- seq ?H ?P=>
 first [apply hyp;member|from_list H P H] end.
Ltac bounded_args H p xs known := lazymatch xs with
 | []=>known
 | ?j::?tail=>let p':=eval hnf in p in lazymatch p' with every ?i ?body =>
   let K:=constr:(read H i j body known ltac:(from_context) eq_refl eq_refl) in
   let b:=eval cbv beta iota delta [rename replace_var Nat.eqb] in (rename i j body) in
   bounded_args H b tail K end end.
Ltac on_args H p xs := let K:=constr:(ltac:(from_context):says H p) in bounded_args H p xs K.
Ltac horn H p xs := let k:=on_args H p xs in
 let rec consume t f := let q:=eval hnf in t in lazymatch q with
 | arr ?a ?b => let pr:=constr:(apply_imp H a b f ltac:(from_context)) in consume b pr
 | _=>f end in lazymatch type of k with says _ ?t=>consume t k end.
