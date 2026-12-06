(** The cut observation can be read with independent physical tags at both keys. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticInductionSyntax
 ArithmeticSubstitutionComposition ArithmeticClauseRenaming.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptShiftNodes Require Space.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
(** e21/e22 tag the original and emitted proof. e23/e24 is the mixed
    offset graph on e5/e6. e25/e26 is an independent original checker. *)
Definition tag (e:env) (source:bool) := if source then SubjectTags.row (Storage.ceiling(e 1))(e 21)
 else SubjectTags.row (Storage.ceiling(e 5))(e 22).
Definition bound (e:env) := Space.fields(e 1)(e 5).
Definition num (e:env) := fact(e 2)(Succ(e 1))Natural.
Definition cut (e:env) k u s y:=fact(e 26)(Succ(e 25))Substitute[k;u;s;y].
Definition offset (e:env) k u y:=ArithmeticOffsetShiftProgram.fact(e 24)(Succ(e 23)) Zero k u y.
Definition raised e k u y:=Or(And(Eq k Zero)(Eq u y))(offset e k u y).
(** Old and new labels occupy 0..7. The remaining fields are the cutoff,
    donor full, old full/marks, new full/marks, donor marks, the active
    lifted donor and the decoded root depth. The depth fixes the cutoff. *)
Definition inputs e c j p y (v:env) :=
 And(Eq j(tj(v 0)(v 1)(v 2)(v 3)))(And(Eq y(tj(v 4)(v 5)(v 6)(v 7)))
 (And(tag e true c(v 10)(v 11))(And(tag e false p(v 12)(v 13))
 (And(tag e true(e 9)(v 9)(v 14))(And(num e[e 12;v 16])
 (And(num e[v 0;Succ(Add(v 16)(v 8))])(raised e(v 8)(v 9)(v 15)))))))).
Definition output e (v:env) := cut e(v 8)(v 15)(v 10)(v 12).
Definition failure e c j p y v := And(inputs e c j p y v)(Not(output e v)).
Definition template := failure (fun i=>Var(21+i))(Var 17)(Var 18)(Var 19)(Var 20)Var.
Definition contract e c j p y := Not(locals 17(bound e)template[c;j;p;y]e).
Definition K := contract (fun i=>Var(4+i))(Var 0)(Var 1)(Var 2)(Var 3).
Lemma bound_sub e f : st f(bound e)=bound(mapped(st f)e).
Proof. unfold bound,Space.fields;cbn [subst_term];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma failure_sub e c j p y v f : subst_formula f(failure e c j p y v)=
 failure(mapped(st f)e)(st f c)(st f j)(st f p)(st f y)(mapped(st f)v).
Proof. unfold failure,inputs,output,cut,raised,offset,num,tag,SubjectTags.row,ArithmeticOffsetShiftProgram.fact,Not;
 cbn [subst_formula];rewrite !ProductRows.tj_sub,!fact_subst;cbn [subst_term map];rewrite !TagPackets.ceiling_sub;reflexivity. Qed.
Lemma failure_at e c j p y v : RoundLogic.call template(front 17 v++[c;j;p;y])e=failure e c j p y v.
Proof. unfold template,RoundLogic.call;rewrite failure_sub;reflexivity. Qed.
Lemma contract_sub e c j p y f : subst_formula f(contract e c j p y)=
 contract(mapped(st f)e)(st f c)(st f j)(st f p)(st f y).
Proof. unfold contract,Not;cbn [subst_formula];rewrite locals_sub,bound_sub;reflexivity. Qed.
Lemma literal e c j p y : RoundLogic.call K[c;j;p;y]e=contract e c j p y.
Proof. unfold RoundLogic.call,K;rewrite contract_sub;reflexivity. Qed.
Lemma bounded_K : bounded K.
Proof. unfold K,contract,Not;apply bounded_imp;[apply locals_bounded|constructor].
 unfold template,failure,inputs,output,Not,tag,cut,num,raised,offset,SubjectTags.row,ArithmeticOffsetShiftProgram.fact.
 repeat first[apply fact_bounded|apply bounded_and|apply bounded_or|apply bounded_imp|constructor].
Qed.
Definition fits G e v:=forall i,i<17->derives G(Le(v i)(bound e)).
Theorem get G e c j p y v (known:derives G(RoundLogic.call K[c;j;p;y]e))(fit:fits G e v)
 (query:derives G(inputs e c j p y v)):derives G(output e v).
Proof.
 rewrite literal in known.
 eapply or_elim;[exact(classical G(output e v))|apply here|].
 apply false_elim. eapply imp_elim;[exact(under _ _ _ known)|].
 eapply(RoundLogic.introduce _ 17 _ _ _ _ v);[intros i hi;apply under,fit,hi|].
 rewrite failure_at. apply and_intro;[apply under,query|apply here].
Qed.
Theorem put G e c j p y
 (write:forall J f,mv G J f->forall v,fits J(act f e)v->
 derives J(inputs(act f e)(rn f c)(rn f j)(rn f p)(rn f y)v)->derives J(output(act f e)v)):
 derives G(RoundLogic.call K[c;j;p;y]e).
Proof.
 rewrite literal;apply imp_intro.
 eapply(RoundLogic.eliminate _ 17 _ _ _ _ _ (here G _));intros J f m v fit bad.
 cbn [map] in bad;rewrite failure_at in bad.
 assert(move:mv G J f)by(intros A H;apply m,under,H).
 eapply imp_elim;[exact(and_right _ _ _ bad)|].
 apply(write J f move v);[|exact(and_left _ _ _ bad)].
 intros i hi;pose proof(fit i hi)as h;unfold bound,Space.fields in h|-*;cbn[rename_term]in h;
 rewrite !TagPackets.ceiling_ren in h;exact h.
Qed.
Print Assumptions bounded_K.
Print Assumptions put.
Print Assumptions get.
