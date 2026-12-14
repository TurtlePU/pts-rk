(** Assemble a single incidence mask from finitely many H rows. The
    address and the assignment word range over the actual model. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Setoid Morphisms Ring Lia.
From Hw Require Export EABoundedBooleanRows EAProofSyntaxAtoms EAAckermannModelCarrier.
From Pi1Limits Require Export FiniteCostPack.
From Pi1Limits Require FiniteCostRows FiniteCostDiagram.
From ModelTruth Require Table.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition false_test:=equal one zero.
Definition either p q:=implies(implies p false_test)q.
Definition merge_test:=either(bit(Var 0)(Var 1))
 (some(Var 2)(both(equal(Var 1)(at_address(Var 4)(Var 0)))(bit(Var 0)(Var 5)))).
Fixpoint number {M}(i:nat):@expr M:=match i with O=>0|S j=>unary 0%nat(number j) end.
Definition id {M}p:=@number M(Table.id p).

Section Masks.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation E:=(@expr M).
Local Abbreviation next:=(@unary M 0%nat).
Lemma number_mon i j:(i<=j)%nat -> @number M i<=number j.
Proof. induction 1;[apply refl;assumption|eapply(trans classic hm);[eassumption|apply next_ge;assumption]]. Qed.
Lemma number_injective i j:@number M i==number j -> i=j.
Proof.
 intros eq;destruct(Nat.lt_trichotomy i j)as [lt|[same|gt]];try assumption;exfalso.
 - apply(succ_not classic hm (number i));pose proof(number_mon (S i) j lt)as bound;
   change(next(number i)<=number j)in bound;now setoid_rewrite <-eq in bound.
 - apply(succ_not classic hm (number j));pose proof(number_mon (S j) i gt)as bound;
   change(next(number j)<=number i)in bound;now setoid_rewrite eq in bound.
Qed.
Lemma no_zero (i:E):~member i 0.
Proof. intros [u [v [_ [vz bit]]]];exact(eaa_member_zero M classic hm u v vz bit). Qed.
Lemma mask (B:E) p xs (small:delta0b TEA(formula_of p)=true):
 exists b, forall a,a<=B -> (member a b <-> holds(push a(environment xs))p).
Proof.
 destruct(assignment hm xs)as [rho args].
 destruct(total hm (next B))as [len hl].
 destruct(ecs_boolean_row_exists M classic hm (formula_of p)rho len small)as [b [_ read]].
 exists(lit b);intros a ab;destruct(total hm a)as [v hv].
 rewrite(member_values classic hm _ (lit b) v b hv (er_eq_refl M A b)),read.
 assert(fit:~er_order M len v).
 { intro bad. apply(succ_not classic hm B).
   eapply(trans classic hm);[apply(proj2(orders hm _ _ _ _ hl hv)),bad|exact ab]. }
 rewrite(sound classic hm p (push a(environment xs))(er_extend M v rho)
   ltac:(intros [|i];[exact hv|apply args]));tauto.
Qed.
Theorem merge (B L i old row:E) : exists out,forall a,a<=B ->
 (member a out <-> member a old \/ exists w,w<=L /\ a==address i w /\ member w row).
Proof.
 destruct(mask B merge_test [old;L;i;row] eq_refl)as [out read];exists out;intros a fit.
 rewrite(read a fit). change (((member a old -> 1==(@nil_value M)) ->
   exists w,w<=L /\ a==address i w /\ member w row) <-> member a old \/ exists w,w<=L /\ a==address i w /\ member w row).
 assert(false:~ 1==(@nil_value M)) by (intro eq;exact(succ_not classic hm 0(eqle classic hm _ _ eq))).
 destruct(classic (member a old \/ ~member a old) ltac:(tauto));tauto.
Qed.
End Masks.

Section Incidence.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Variable L:er_carrier M.
Variable slots:nat.
Variable context:er_valuation M.
Definition reads p word:=er_formula_denote M (er_extend M word context) (FiniteCostRows.test slots p).
Local Abbreviation E:=(@expr M).
Theorem incidence xs (I:E):
 exists bits,forall p word,id p<=I -> er_order M word L ->
 (member(address(id p)(lit word))bits <-> In p xs /\ reads p word).
Proof.
 induction xs as [|p xs [old ih]].
 - exists 0;intros p word _ _;split;[intro h;exfalso;exact(no_zero classic hm _ h)|intros [[] _]].
 - destruct(er_unary_total M A 0 L)as [len sl].
   destruct(ecs_boolean_row_exists M classic hm (FiniteCostRows.test slots p)context len
     ltac:(apply FiniteCostRows.bounded_unpack;reflexivity))as [row [paid read]].
   destruct(merge classic hm (address I(lit L))(lit L)(id p)old(lit row))as [out add];exists out.
   intros q word idfit wl.
   assert(small:lit word<=lit L)by(exists word,L;split;[apply er_eq_refl,A|split;[apply er_eq_refl,A|exact wl]]).
   rewrite(add _ (address_mon classic hm _ _ _ _ idfit small)),(ih q word idfit wl).
   assert(at_word:member(lit word)(lit row) <-> reads p word).
   { rewrite(member_values classic hm (lit word)(lit row)word row(er_eq_refl M A word)(er_eq_refl M A row)),
       (read word).
     assert(fit:~er_order M len word)by(intro bad;apply(ean_successor_strict M classic hm L len sl);
       exact(ean_order_transitive M classic hm len word L bad wl)).
     unfold reads;tauto. }
   split.
   + intros [[inside yes]|[e [_ [eq bit]]]];[split;[right;exact inside|exact yes]|].
     destruct(injective classic hm _ _ _ _ eq)as [codes same_word].
     assert(same:q=p)by(apply Table.id_inj;apply(number_injective classic hm);exact codes).
     subst q;split;[left;reflexivity|apply at_word].
     exact(proj2(member_congr (lit word)e(lit row)same_word)bit).
   + intros [[same|inside] yes];[subst q;right;exists(lit word);split;[exact small|split;[reflexivity|now apply at_word]]|left;auto].
Qed.
Definition query per data i word:=some data(equal(ren_term S data)
 (mul(Var 0)(succ(mul(succ(at_address(ren_term S i)(ren_term S word)))(ren_term S per))))).
Definition physical_entry (per data i word:er_carrier M) :=
 er_formula_denote M (enc_values M [per;data;i;word])
    (formula_of(query(Var 0)(Var 1)(Var 2)(Var 3))).
Lemma entry_exact per data i word :
 physical_entry per data i word <-> divides(factor(lit per)(address(lit i)(lit word)))(lit data).
Proof.
 set(env:=environment [lit per;lit data;lit i;lit word]).
 unfold physical_entry;rewrite <-(sound classic hm _ env (enc_values M [per;data;i;word])
    ltac:(intros [|[|[|[|j]]]];try apply er_eq_refl,A;destruct j;apply er_eq_refl,A)).
 change ((exists q,q<=lit data /\ lit data==q*unary 0%nat(unary 0%nat(address(lit i)(lit word))*lit per)) <-> divides(factor(lit per)(address(lit i)(lit word)))(lit data)).
 rewrite <-(bounded_div classic hm _ _ (factor_pos classic hm (lit per)(address(lit i)(lit word)))).
 set(f:=factor(lit per)(address(lit i)(lit word))).
 assert(eq:unary 0%nat(unary 0%nat(address(lit i)(lit word))*lit per)==f).
 { unfold f,factor;setoid_rewrite(succ_plus hm (unary 0%nat(address(lit i)(lit word))*lit per));setoid_rewrite(succ_plus hm (address(lit i)(lit word)));reflexivity. }
 setoid_rewrite eq. split;intros [q [fit hit]];exists q;split;[exact fit| |exact fit|].
 all: setoid_rewrite hit;apply times_comm;assumption.
Qed.

Theorem from_tests xs:
 let I:=@number M(FiniteCostDiagram.highest xs) in let B:=address I(lit L) in
 exists per data, lit per<=period_bound B /\ lit data<=payload_bound B /\ 1<=lit per /\
 forall p,In p xs -> forall i word, eval(id p)i -> er_order M word L ->
 (physical_entry per data i word <-> reads p word).
Proof.
 intros I B;destruct(incidence xs I)as [bits mask].
 destruct(from_bits classic hm B bits)as [cp [b [cf [bf [pos read]]]]].
 destruct(total hm cp)as [per perv],(total hm b)as [data datav].
 assert(ce:cp==lit per)by(apply(proj2(values hm cp(lit per)per per perv(er_eq_refl M A per))),er_eq_refl,A).
 assert(be:b==lit data)by(apply(proj2(values hm b(lit data)data data datav(er_eq_refl M A data))),er_eq_refl,A).
 exists per,data;setoid_rewrite <-ce;setoid_rewrite <-be;split;[exact cf|split;[exact bf|split;[exact pos|]]].
 intros p inside i word iv wl.
 assert(ie:id p==lit i)by(apply(proj2(values hm (id p)(lit i)i i iv(er_eq_refl M A i))),er_eq_refl,A).
 assert(fi:id p<=I)by(apply number_mon;[exact classic|exact hm|apply FiniteCostDiagram.listed,inside]).
 assert(fw:lit word<=lit L)by(exists word,L;split;[apply er_eq_refl,A|split;[apply er_eq_refl,A|exact wl]]).
 rewrite entry_exact;setoid_rewrite <-ce;setoid_rewrite <-be;setoid_rewrite <-ie.
 rewrite(read _ (address_mon classic hm _ _ _ _ fi fw)),(mask p word fi wl);tauto.
Qed.
End Incidence.
Section Readback.
Context {M:ea_rel_structure}(classic:h_classical)(hm:er_model M).
Let A:=er_model_algebra M hm.
Variables c D n width L:er_carrier M.
Variable z:eah_carrier M D.
Variable slots:nat.
Let H:=eah_structure M c D n D D z.
Definition valuation word tau:=FiniteCostRows.digits M D width slots word tau /\
 forall i,(slots<=i)%nat -> er_zero M(eah_value M D(tau i)).
Theorem from_rows xs (lang:Forall(fun p=>formula_wf TH p=true)xs):
 let I:=@number M(FiniteCostDiagram.highest xs) in let B:=address I(lit L) in
 exists per data, lit per<=period_bound B /\ lit data<=payload_bound B /\ 1<=lit per /\
 forall p,In p xs -> forall i word tau, eval(id p)i -> er_order M word L -> valuation word tau ->
 (physical_entry per data i word <-> er_formula_denote H tau p).
Proof.
 intros I B;destruct(from_tests classic hm L slots (enc_values M [c;D;n;width])xs)as [per [data [pc [dc [pos read]]]]].
 exists per,data;split;[exact pc|split;[exact dc|split;[exact pos|]]].
 intros p seen i word tau iv wl [ds tail];rewrite(read p seen i word iv wl).
 unfold reads,FiniteCostRows.test. apply(FiniteCostRows.decode M classic hm c D n width z slots
   (Var 1)(Var 2)(Var 3)(Var 0)(Var 4)(fun _=>zero)p _ tau word);
   try (apply er_var_eval,A);try assumption. now apply (proj1(Forall_forall _ _)lang).
Qed.
End Readback.
Print Assumptions merge.
Print Assumptions incidence.
Print Assumptions from_rows.
