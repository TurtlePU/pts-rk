(** Compile a bounded first-order matrix into primitive functional R proofs
    of the correct sign at arbitrary numeral inputs. The rank is selected
    before the valuation, output context, or truth value is supplied. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require FiniteFold.
From FiniteReflection Require Reading.
From Pi1Reflection Require DiagramMatrix.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofCases GroundProofOrder GroundProofAtoms GroundProofLogic GroundProofBinders.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Local Abbreviation level := GroundDegreeCases.level.
Inductive bounded {n} : formula n -> Type :=
| eq_ x y : bounded (equal x y) | le_ x y : bounded (less_equal x y)
| bot : bounded falsity
| imp p q : bounded p -> bounded q -> bounded (implication p q)
| and_ p q : bounded p -> bounded q -> bounded (conjunction p q)
| all_ t p : @bounded (S n) p -> bounded (universal(implication(less_equal(variable fzero)(Reading.raise t))p))
| ex_ t p : @bounded (S n) p -> bounded (existential(conjunction(less_equal(variable fzero)(Reading.raise t))p)).
Lemma admitted n p (old:@DiagramMatrix.bounded_fo n p) : inhabited (bounded p).
Proof. induction old;repeat match goal with h:inhabited _ |- _=>destruct h end;constructor;constructor;assumption. Qed.
Fixpoint truth {n} (p:formula n) (v:Fin n->nat) : Prop := match p with
 | equal t u=>value v t=value v u | less_equal t u=>value v t<=value v u | falsity=>False
 | implication p q=>truth p v->truth q v | conjunction p q=>truth p v /\ truth q v
 | disjunction p q=>truth p v \/ truth q v | universal p=>forall i, truth p (add_digit v i)
 | existential p=>exists i,truth p (add_digit v i) end.
Lemma raised {a} (t:term a) v i : value (add_digit v i)(Reading.raise t)=value v t.
Proof. unfold Reading.raise;induction t;cbn [trename value add_digit fin_match];first [reflexivity|congruence]. Qed.
Definition ground {a} (p:formula a) (v:Fin a->nat) m := fsubst(digits m v)p.
Record report {n} (p:formula n) (v:Fin n->nat) k := Show {
 bit : bool; correct : bit=true <-> truth p v;
 issue : forall m (G:list(formula m)),ticket k G(signed bit (ground p v m)) }.
Arguments bit {_ _ _ _} _.
Arguments correct {_ _ _ _} _.
Arguments issue {_ _ _ _} _ _ _.
Definition compiler {n}(p:formula n) := {k:nat & forall v, report p v k}.
Lemma ground_rank {n} (p:formula n) v m : level(ground p v m)=level p.
Proof. apply GroundDegreeCases.level_substitution. Qed.
Definition inner {n} (p:formula(S n)) (v:Fin n->nat) : family :=
 fun m x=>fsubst(fin_match x (digits m v))p.
Lemma inner_stable {n} (p:formula(S n)) v : stable(inner p v).
Proof. intros m x;unfold inner,instantiate;rewrite formulas;apply fsubst_ext. intro j;dependent elimination j;
 [reflexivity|cbn[fin_match digits];apply FiniteFold.subst_numeral]. Qed.
Lemma inner_numeric {n} (p:formula(S n)) v m i : inner p v m (numeral i)=ground p (add_digit v i) m.
Proof. apply fsubst_ext. intro j;dependent elimination j;reflexivity. Qed.
Definition bound_term {n} (t:term n) v m := tsubst(digits m v)t.
Lemma bound_shift {n} (t:term n) v m : trename fsucc(bound_term t v m)=bound_term t v(S m).
Proof. unfold bound_term;rewrite ren_after;apply tsubst_ext. intro i;apply FiniteFold.rename_numeral. Qed.
Lemma binder_shape {n} (p:formula(S n)) v m : fsubst(lift_sub(digits m v))p=inner p v(S m)(variable fzero).
Proof. apply fsubst_ext. intro j;dependent elimination j;[reflexivity|cbn [lift_sub fin_match digits];apply FiniteFold.rename_numeral]. Qed.
Lemma all_shape {n} (p:formula(S n)) t v m :
 ground (universal(implication(less_equal(variable fzero)(Reading.raise t))p))v m = all_at(bound_term t v)(inner p v)m.
Proof. unfold ground,all_at,range,bound_term,Reading.raise;cbn [fsubst tsubst lift_sub fin_match].
 rewrite weaken_body,binder_shape;reflexivity. Qed.
Lemma some_shape {n} (p:formula(S n)) t v m :
 ground (existential(conjunction(less_equal(variable fzero)(Reading.raise t))p))v m = some_at(bound_term t v)(inner p v)m.
Proof. unfold ground,some_at,range,bound_term,Reading.raise;cbn [fsubst tsubst lift_sub fin_match].
 rewrite weaken_body,binder_shape;reflexivity. Qed.

Definition scan (f:nat->bool) (wanted:bool) : forall bound,
 sum (forall i,i<=bound->f i=wanted) {i:nat | i<=bound /\ f i<>wanted}.
Proof.
 induction bound as [|n ih].
 - destruct(Bool.bool_dec (f 0) wanted)as [yes|no];[left;intros i hi;replace i with 0 by lia;exact yes|right;exists 0;auto].
 - destruct ih as [all|[i [small off]]];[|right;exists i;split;[lia|exact off]].
   destruct(Bool.bool_dec (f(S n)) wanted)as [yes|no];[left|right;exists(S n);auto].
   intros i fit;destruct(Nat.eq_dec i(S n))as [->|other];[exact yes|apply all;lia].
Defined.
Lemma atom_compile {n} order (x y:term n) : compiler(atom order x y).
Proof.
 exists 13. intro v. refine(@Show _ _ _ _ (verdict order(value v x)(value v y)) _ _).
 - destruct order;[apply Nat.leb_le|apply Nat.eqb_eq].
 - intros m G. destruct order;[exact(GroundProofAtoms.decide G true v x y)|exact(GroundProofAtoms.decide G false v x y)].
Defined.
Lemma bottom n : compiler (@falsity n).
Proof. exists 2. intro v. refine(@Show _ _ _ _ false _ _);[split;[discriminate|contradiction]|].
 intros m G. apply has_neg;[change(2<=2);lia|apply assume;[now left|change(1<=2);lia]]. Defined.
Lemma compound {n} (p q:formula n) (l:compiler p) (r:compiler q) flag :
 compiler(if flag:bool then implication p q else conjunction p q).
Proof.
 destruct l as [i left],r as [j right];set (k:=Nat.max i j + Nat.max(level p)(level q)+4);exists k;intro v.
 specialize(left v);specialize(right v). set (b:=if flag then implb(bit left)(bit right) else andb(bit left)(bit right)).
 refine(@Show _ _ _ _ b _ _).
 - unfold b;destruct flag;cbn [truth];[rewrite implb_true_iff|rewrite andb_true_iff];now rewrite !correct.
 - intros m G;unfold b;destruct flag;cbn [ground fsubst].
   + change(ticket k G(signed (implb(bit left)(bit right)) (implication (ground p v m)(ground q v m)))).
     eapply implication_report;[rewrite !ground_rank;unfold k;lia|apply(lift (k:=i));[unfold k;lia|apply issue]|apply(lift (k:=j));[unfold k;lia|apply issue]].
   + change(ticket k G(signed (andb(bit left)(bit right)) (conjunction (ground p v m)(ground q v m)))).
     eapply and_report;[rewrite !ground_rank;unfold k;lia|apply(lift (k:=i));[unfold k;lia|apply issue]|apply(lift (k:=j));[unfold k;lia|apply issue]].
Defined.

Lemma quantifier {n} (p:formula(S n)) (t:term n) (source:compiler p) (every:bool) :
 compiler(if every then universal(implication(less_equal(variable fzero)(Reading.raise t))p)
          else existential(conjunction(less_equal(variable fzero)(Reading.raise t))p)).
Proof.
 destruct source as [k provider]. set (K:=Nat.max k (Nat.max 16 (level p+5)));exists K;intro v.
 set (N:=value v t). set (child:=fun i=>provider(add_digit v i)). set (test:=fun i=>bit(child i)).
 set(F:=inner p v). set(b:=bound_term t v).
 assert(formed:forall m x,level(F m x)=level p)by(intros;apply GroundDegreeCases.level_substitution).
 assert(room:Nat.max 16(level p+5)<=K)by apply Nat.le_max_r.
 assert(b_eval:forall m (G:list(formula m)),ticket K G(equal(b m)(numeral N)))by(intros;apply evaluate;lia).
 assert(at_num:forall i j G,ticket K G(signed(test i)(F j(numeral i)))).
 { intros i j G;unfold F;rewrite inner_numeric. apply(lift(k:=k));[apply Nat.le_max_l|exact(issue(child i) j G)]. }
 assert(yes:forall i,test i=true <-> truth p(add_digit v i))by(intro;apply correct).
 destruct every.
 - destruct(scan test true N) as [all|[i [small failure]]].
   + refine(@Show _ _ _ _ true _ _).
     * split;[|reflexivity]. intros _ i. cbn [truth value add_digit fin_match];rewrite raised;intro small.
       apply yes,all,small.
     * intros m G;cbn [signed];rewrite all_shape. apply (all_yes b F N (level p) K (inner_stable p v) (bound_shift t v) formed room b_eval m G).
       intros i small j C;specialize(at_num i j C);now rewrite(all i small) in at_num.
   + assert(fail:test i=false)by(destruct(test i);congruence). refine(@Show _ _ _ _ false _ _).
     * split;[discriminate|]. intro h;specialize(h i);cbn[truth value add_digit fin_match]in h;rewrite raised in h.
       exfalso;apply failure,yes,h,small.
     * intros m G;cbn [signed];rewrite all_shape. apply (all_no b F N (level p) K (inner_stable p v) formed room b_eval m G i small).
       intro C;specialize(at_num i m C);now rewrite fail in at_num.
 - destruct(scan test false N) as [none|[i [small success]]].
   + refine(@Show _ _ _ _ false _ _).
     * split;[discriminate|]. intros [i [small valid]]. change(i<=value(add_digit v i)(Reading.raise t))in small;rewrite raised in small.
       specialize(none i small). apply yes in valid;congruence.
     * intros m G;cbn [signed];rewrite some_shape. apply (some_no b F N (level p) K (inner_stable p v) (bound_shift t v) formed room b_eval m G).
       intros i small j C;specialize(at_num i j C);now rewrite(none i small) in at_num.
   + assert(hit:test i=true)by(destruct(test i);congruence). refine(@Show _ _ _ _ true _ _).
     * split;[|reflexivity]. intros _. exists i;split;[cbn [truth value add_digit fin_match];now rewrite raised|apply yes,hit].
     * intros m G;cbn [signed];rewrite some_shape. apply (some_yes b F N (level p) K (inner_stable p v) formed room b_eval m G i small).
       specialize(at_num i m G);now rewrite hit in at_num.
Defined.
Definition compile {n} (p:formula n) (legal:bounded p):compiler p.
Proof.
 induction legal as [n x y|n x y|n|n p q a left b right|n p q a left b right|n t p a child|n t p a child].
 - exact(atom_compile false x y).
 - exact(atom_compile true x y).
 - apply bottom.
 - exact(compound p q left right true).
 - exact(compound p q left right false).
 - exact(quantifier p t child true).
 - exact(quantifier p t child false).
Defined.
Theorem arbitrary {n} p (syntax:@DiagramMatrix.bounded_fo n p) : inhabited(compiler p).
Proof. destruct(admitted n p syntax) as [tree]. constructor;apply compile,tree. Qed.
Print Assumptions compile.
Print Assumptions arbitrary.
