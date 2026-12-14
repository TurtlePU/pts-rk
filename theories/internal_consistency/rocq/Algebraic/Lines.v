(** Each selected diagram is fixed for the entire Hilbert deduction.
    Generalization extends the assignment with a fresh admitted object. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Hilbert Theories.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From TableHierarchy Require Language Check.
From OrdinalTable Require Binders.
From ModelQuery Require Import World.
From ModelQuery Require Syntax.
From Algebraic Require Admission Domain Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module L := TableHierarchy.Language.
Module B := OrdinalTable.Binders.
Definition frame w (v:nat->term(dim w)) :=
 v 0=bank w 0 /\ v 1=bank w 5 /\ v 2=bank w 6 /\ v 3=bank w 11.
Definition valid w p := forall j,move w j -> forall (v:nat->term(dim j)) f env,
 frame j v -> (forall i,env i<f) -> (forall i,proves j(ModelQuery.Syntax.cap j 0 (B.slot v(env i)))) ->
 proves j(B.read v(L.interpret p f env)).
Lemma mp w p q : valid w(H.Imp p q) -> valid w p -> valid w q.
Proof.
 intros arrow prem j g v f env physical fresh admitted.
 exact(implication_elim _ _ _ _ (arrow j g v f env physical fresh admitted)
                               (prem j g v f env physical fresh admitted)).
Qed.
Lemma gen w p : valid w p -> valid w(H.All p).
Proof.
 intros body j g v f env physical fresh admitted.
 pose(A:=less_equal(variable fzero)(trename fsucc(v 0))).
 set (k:=World.extend j A).
 apply universal_intro,implication_intro.
 change (derives (less_equal (B.slot(Uniform.Language.up v(B.reg f))f)(trename fsucc(v 0))::map(frename fsucc)(ctx j))
          (B.read(Uniform.Language.up v(B.reg f))(L.interpret p(S f)(L.push f env)))).
 rewrite B.up_new.
 apply(body k (World.comp g(World.enter j A))).
 - destruct physical as [t [u [s h]]];unfold frame,k,World.extend,World.push,World.up,Uniform.Language.up,set,B.reg;cbn;repeat split;congruence.
 - intros [|i];cbn [L.push];[lia|specialize(fresh i);lia].
 - intros [|i].
   + change(proves k(ModelQuery.Syntax.cap k 0(B.slot(Uniform.Language.up v(B.reg f))f))). rewrite B.up_new. change (proves k(less_equal(variable fzero)(trename fsucc(bank j 0)))).
     rewrite <-(proj1 physical);exact(here_rule _ A).
   + change(proves k(ModelQuery.Syntax.cap k 0(B.slot(Uniform.Language.up v(B.reg f))(env i)))). rewrite B.up_old by apply fresh. pose proof(World.transport (World.enter j A) _ (admitted i))as ok.
     exact ok.
Qed.
Definition used {tag} (ax:tag->option H.formula) w (cert:Hilbert.proof_data tag) :=
 forall t p,In (@Hilbert.Line tag p (Hilbert.Ax t))cert -> ax t=Some p -> valid w p.
Lemma one {tag} ax w prev (l:Hilbert.line tag) (hyp:Forall(valid w)prev)
 (local:used ax w [l]) (ok:Hilbert.check_line ax prev l=true): valid w(Hilbert.claim l).
Proof.
 destruct l as [c [t|i j|i]];cbn in ok|-*.
 - destruct(ax t)as[p|]eqn:axp;try discriminate;apply H.formula_eqb_eq in ok;subst;apply(local t c);[now left|exact axp].
 - destruct(nth_error prev i)as[a|]eqn:ai;try discriminate;destruct a;try discriminate.
   destruct(nth_error prev j)as[b|]eqn:bj;try discriminate.
   apply andb_true_iff in ok as [same result];apply H.formula_eqb_eq in same,result;subst.
   eapply mp; eapply Hilbert.forall_nth_error;eassumption.
 - destruct(nth_error prev i)as[a|]eqn:ai;try discriminate;apply H.formula_eqb_eq in ok;subst;apply gen.
   eapply Hilbert.forall_nth_error;eassumption.
Qed.
Lemma all_lines {tag} ax w (cert:Hilbert.proof_data tag) :
 used ax w cert -> forall prev, Forall(valid w)prev -> Hilbert.check_lines ax prev cert=true ->
 Forall(valid w)(map Hilbert.claim cert).
Proof.
 induction cert as[|l rest ih];intros axiom prev hist ok;[constructor|].
 cbn in ok;apply andb_true_iff in ok as [head tail].
 assert(line:valid w(Hilbert.claim l)).
 { apply(one ax w prev l hist);[intros t p [eq|[]];apply axiom;now left|exact head]. }
 constructor;[exact line|]. apply(ih (fun t p inside=>axiom t p (or_intror inside)) (prev++[Hilbert.claim l]));[|exact tail].
 apply Forall_app;split;[exact hist|constructor;[exact line|constructor]].
Qed.
Theorem replay {tag} ax w (cert:Hilbert.proof_data tag) p (axioms:used ax w cert)
 (ok:Hilbert.check ax cert p=true):valid w p.
Proof.
 pose proof (Hilbert.check_last _ _ _ ok) as last.
 unfold Hilbert.last_claim in last.
 eapply Hilbert.forall_nth_error;[apply(all_lines ax w cert axioms []);[constructor|exact(Hilbert.check_valid _ _ _ ok)]|exact last].
Qed.
Print Assumptions gen.
Print Assumptions replay.
