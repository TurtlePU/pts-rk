(** Separate by a numerical predicate on the member and a parameter. A
    predicate may contain quantifiers. Its interpretation is independent
    of changes to the name domain, and its only free inputs are i and b. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelSelection Require Search SearchBounded.
From RankSep Require Import Rules Mask Edges Domain Singleton.
From RankMeet Require Import Rows Least.
From RankPrefix Require Bank SearchBank Trim.
Import FirstOrder FunctionalSyntax ListNotations.

Record pattern := {
 syntax : nat->nat->form;
 meaning : forall {n}, term n->term n->formula n;
 scoped : forall k i b,k<>i->k<>b->free k(syntax i b)=false;
 expansion : forall C n (e:nat->term n) i b,read C e(syntax i b)=meaning(e i)(e b)
}.
Arguments meaning _ {n}.
Section Selection.
Variable P:pattern.
Variable menu:list form.
Local Abbreviation C := (Bank.condition menu).
Definition required i:=meet(digit i 2)(syntax P i 0).
Definition covers x:=all 9(imp(required 9)(digit 9 x)).
Definition least:=bounded 10(V 2)(imp(covers 10)(leq 4 10)).
Definition guard:=meet(leq 4 2)(meet(covers 4)least).
Definition winner:=ex 4 guard.
Definition exact_bits:=all 6(meet(imp(digit 6 4)(required 6))(imp(required 6)(digit 6 4))).
Definition output:=witness 4(V 2)exact_bits.
Definition clause:=Bank.cover_clause(syntax P).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Local Ltac fetch e H F:=constr:(mem C H F ltac:(cbn;tauto) _ e).
Local Ltac clear_register :=
 cbn [required covers least guard winner exact_bits witness leq smaller retention
   bounded digit bin no free existsb fst snd Cut.in_term Nat.eqb
   deletion output named covered unary cap];
 repeat match goal with |-context[free ?k(syntax ?p ?i ?b)]=>
  rewrite(scoped p k i b ltac:(discriminate) ltac:(discriminate)) end;reflexivity.
Local Ltac genr:=apply gen;[clear_register|].
Local Ltac unpack i F:=eapply(open_at _ _ i F);[clear_register| |].

Lemma replace_observer {n} G (i j b:term n)(eq:derives G(equal i j)):
 derives G(meaning P i b)->derives G(meaning P j b).
Proof.
 set(e:=set empty 2 b).
 assert(inst:forall x,instantiate(read window(up e 3)(syntax P 3 2))x=meaning P x b)
 by(intro;rewrite instance,expansion;reflexivity).
 intro observation;rewrite <-(inst j);eapply equality_replace;[exact eq|rewrite inst;exact observation].
Qed.
Lemma repaired:seq C[smaller;covers 4;no(required 6)](covers 10).
Proof.
 genr;assume;apply(have C _ (no(bin Id(V 9)(V 6)))).
 { assume;apply(useA _ _(required 6));[hyp|].
   match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H (required 9) in pose(x:=p);
    let p:=fetch e H (bin Id(V 9)(V 6)) in pose(E:=p)end.
   apply conjunction_intro;[exact(move_bit _ _ _ _ E(lhs x))|].
   rewrite expansion;apply(replace_observer _ (e 9)(e 6) _ E).
   rewrite <-(expansion P C _ e 9 0);exact(rhs x). }
 apply(useA _ _(digit 9 4)).
 - apply(useA _ _ (no(bin Id(V 9)(V 6))));[apply(take _ _ 9);apply(right _ _ (no(leq 4 10))),(right _ _ (leq 10 4));hyp|hyp].
 - apply(useA _ _(required 9));[apply(take _ _ 9);hyp|hyp].
Qed.
Lemma tighten:seq C[guard;deletion;named true 2 3]exact_bits.
Proof.
 genr;apply pair;assume.
 - apply(cases _ _ (required 6));[hyp|apply falseE].
   unpack 10 smaller.
   { apply(useA _ _ (digit 6 4));[apply(take _ _ 6);
     apply(useA _ _ (leq 4 2));[apply(take _ _ 4);hyp|apply(left _ _ _ (meet(covers 4)least));hyp]|hyp]. }
   apply(useA _ _(leq 4 10));[apply(left _ _ _ retention),(right _ _(leq 10 4));hyp|].
   apply(useA _ _ (covers 10));[apply(useA _ _ (leq 10 2));[apply(take _ _ 10);
     apply(right _ _(covers 4)),(right _ _(leq 4 2));hyp|]|].
   + match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H (named true 2 3) in pose(nm:=p);
     let p:=fetch e H guard in pose(g:=p);let p:=fetch e H smaller in pose(sm:=p)end.
     rewrite Bank.read_name in nm by discriminate.
     exact(Cut.below_twice _ (e 2)(e 4)(e 10)(admitted_good _ _ _ (Bank.original _ _ _ _ nm))(lhs g)(lhs sm)).
   + apply(have C _ (covers 4));[apply(left _ _ _ least),(right _ _(leq 4 2));hyp|inherited repaired].
 - match goal with |-seq _ ?H _=>intros n e;let p:=fetch e H guard in pose(g:=p);let p:=fetch e H (required 6) in pose(b:=p)end.
   pose(rule:=all_at C _ e 9 (imp(required 9)(digit 9 4)) (e 6)(lhs(rhs g))).
   eapply implication_elim;[exact rule|apply conjunction_intro;[exact(lhs b)|]].
   rewrite expansion;match goal with |-derives ?J _=>change(derives J (meaning P (e 6)(e 0)))end;rewrite <-(expansion P C _ e 6 0);exact(rhs b).
Qed.

Local Notation "'zv'" := (variable fzero).
Local Notation "'sh' t" := (trename fsucc t) (at level 10).
Definition cover_at {n}(a b x:term n):=universal(implication
 (conjunction(HierarchyTest.Graphs.bit zv(sh a))(meaning P zv(sh b)))
 (HierarchyTest.Graphs.bit zv(sh x))).
Lemma language {n}(e:nat->term n) x (distinct:x<>9):
 read C e(covers x)=cover_at(e 2)(e 0)(e x).
Proof. cbn [covers required read];rewrite expansion;unfold cover_at;unfold digit,bin;cbn [read evaluate tm];
 unfold up,set;rewrite(proj2(Nat.eqb_neq x 9)distinct);reflexivity. Qed.
Lemma filter_at {n} (x a b:term n):SearchBank.at3 clause x a b=cover_at a b x.
Proof. unfold SearchBank.at3,clause,Bank.cover_clause;cbn [read];rewrite expansion;reflexivity. Qed.
Lemma winner_at {n}(e:nat->term n):read C e winner=SearchBank.minimum clause(e 2)(e 0)(e 2).
Proof. unfold winner,guard,least,bounded,leq,SearchBank.minimum,SearchBank.test;
 cbn [read];rewrite !filter_at,!language by discriminate;reflexivity. Qed.
Lemma select (listed:In clause menu):seq C[named true 2 3;Trim.small 2;Trim.paid]winner.
Proof.
 intros n e;set(H:=[named true 2 3;Trim.small 2;Trim.paid]).
 let v:=fetch e H Trim.paid in pose(t:=v).
 let v:=fetch e H (Trim.small 2) in pose(fit:=v).
 let v:=fetch e H (named true 2 3) in pose(nm:=v).
 rewrite Bank.read_name in nm by discriminate.
 pose(dec:=SearchBank.choose _ clause _ (e 2)(e 0)(e 2)
  (SearchBank.lookup _ menu _ _ listed(lhs(rhs t)))fit).
 rewrite winner_at;eapply disjunction_elim;[exact dec| |apply here_rule].
 pose(ref:=Cut.reflexive _ _ (admitted_good _ _ _ (Bank.original _ _ _ _ nm))).
 apply source_ex_falso;eapply implication_elim;[apply (Search.absent_at _ (SearchBank.test clause(e 2)(e 0))(e 2)(e 2));[apply here_rule|apply under;exact ref]|].
 unfold SearchBank.test,instantiate;rewrite SearchBank.sub3,!instance_shift_term,filter_at.
 apply universal_intro,implication_intro;exact(lhs(here_rule _ _)).
Qed.
Theorem collect (listed:In clause menu):seq C[named true 2 3]output.
Proof.
 unpack 32 (meet Trim.paid(Trim.small 3));[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 apply(have C _ (Trim.small 2)).
 { intros n e;set(H:=[meet Trim.paid(Trim.small 3);named true 2 3]).
   let v:=fetch e H (named true 2 3) in pose(nm:=v);rewrite Bank.read_name in nm by discriminate.
   pose(a:=Domain.original _ true _ _ (Bank.original _ _ _ _ nm)).
   let v:=fetch e H (meet Trim.paid(Trim.small 3)) in pose(t:=v).
   exact(Cut.below_twice _ _ _ _(Edges.good _ _ (lhs(lhs t)))(rhs t)(RankExt.Endpoint.band_bound _ _ _ a)). }
 apply(have C _ Trim.paid);[apply(left _ _ _(Trim.small 3));hyp|].
 apply(have C _ winner);[inherited (select listed)|].
 apply(have C _ deletion);[inherited (Trim.deletion menu)|].
 unpack 4 guard;[hyp|apply give,pair;[apply(left _ _ _ (meet(covers 4)least));hyp|inherited tighten]].
Qed.
End Selection.
Print Assumptions collect.
