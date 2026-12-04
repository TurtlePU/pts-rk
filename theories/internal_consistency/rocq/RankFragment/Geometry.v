(** Extensionality and hierarchy for every term instance in the same model
    as the finite separation family. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require Import FiniteFold.
From RankSep Require Import Logic Domain.
From RankSep Require Preserve.
From RankPrefix Require Bank Sentences.
From RankFragment Require Import Reading Reference Binder Choice World Calculus Locality.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Lemma closure menu H i r a h (rf:r<>32)(hf:h<>32):seq (Bank.condition menu) H(named true a h)->
 seq (Bank.condition menu) H(named false i r)->seq (Bank.condition menu) H(Domain.member i r a h)->
 seq (Bank.condition menu) H(named true i r).
Proof. intros A I M n e;rewrite Bank.read_name by exact rf.
 pose(parent:=A n e);rewrite Bank.read_name in parent by exact hf.
 apply conjunction_intro;[apply I|exact(Bank.inherit _ _ _ _(rhs parent)(lhs(lhs(M n e))))]. Qed.
Definition template:=RankExt.Sentences.axiom.
Definition instance h:=if h:bool then Theories.hierarchy_formula else Theories.extensionality_formula.
Lemma closed_template {n} menu h:derives [] (@at_name n menu(fun _=>(zero,zero))(H.All(H.All(template h)))).
Proof. rewrite <-(Reading.literal menu (H.All(H.All(template h))) Uniform.Language.empty 0 L.origin
 (fun _=>(zero,zero)) ltac:(intro;split;exact I) ltac:(intro;reflexivity)).
 destruct h;[exact(Preserve.hierarchy _ (closure menu)n Uniform.Language.empty)|
 exact(Preserve.extensional _ (closure menu)n Uniform.Language.empty)]. Qed.
Theorem realizes h ps a b:law ps(instance h a b).
Proof.
 intros n G u v cl chosen args;pose(ok:=conj cl(conj chosen args):inputs G ps u v).
 assert(local:same(instance h a b))by(destruct h;[apply Locality.hierarchy|apply Locality.extensional]).
 apply(proj1(local _ G ps u v ok)).
 pose(A:=term_at v a);pose(B:=term_at v b).
 pose(na:=widen _ ps u A chosen(Calculus.wf_term G ps u v a cl chosen args)).
 pose(nb:=widen _ ps u B chosen(Calculus.wf_term G ps u v b cl chosen args)).
 pose(base:=weakening _ _ (closed_template (reference ps) h) G ltac:(intros z [])).
 pose(first:=Binder.specialize _ _ G _ B nb base).
 pose(second:=Binder.specialize _ _ G _ A na first).
 set(s:=fun i=>match i with 0=>a|1=>b|_=>H.Var i end).
 assert(eq:H.subst s(template h)=instance h a b)by(destruct h;reflexivity).
 rewrite <-eq;change (derives G(Choice.read ps None v(H.subst s(template h)))).
 rewrite(Calculus.subst ps (template h) None v (fun i=>term_at v(s i)) s (fun _=>eq_refl)).
 change(derives G(at_name(reference ps)(fun i=>term_at v(s i))(template h))).
 erewrite <-Assignment.agree;[exact second|].
 intros [|[|i]] fit;try reflexivity;destruct h;cbn in fit;lia.
Qed.
Print Assumptions realizes.
