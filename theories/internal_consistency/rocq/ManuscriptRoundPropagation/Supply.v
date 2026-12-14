(** Allocate the auxiliary raw service and the four receivers used for a
    single physical edge. Each table has its own numerical capacity bound. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticFiniteChoiceConstruction ArithmeticInductionSyntax ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses ArithmeticCheckerFacts
 ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
From ManuscriptArithmeticPass Require DegreeProgram PassRows RawViews.
From ManuscriptFixedPass Require Allocation.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptPassRounds Require Import RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition price V:=ArithmeticFiniteSetActions.capacity(Succ V).
Inductive kind:=raw|typing|labels|caps|passes.
Definition real k V W R H:=match k with
 |raw=>RawViews.old V H|typing=>TypingProgram.model V R(Succ W)H|labels=>CertificateLabels.model V H
 |caps=>DegreeCaps.table V W R H|passes=>DegreeProgram.table V W R H end.
Lemma real_ren k V W R H f:rename_formula f(real k V W R H)=real k(rn f V)(rn f W)(rn f R)(rn f H).
Proof. destruct k;[apply Allocation.old_ren| | | |apply PassRows.table_ren];
 cbn [real];unfold TypingProgram.model,CertificateLabels.model,DegreeCaps.table;
 rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition open_one k G V W R Z
 (use:forall J f,mv G J f->forall H,derives J(Le H(price(rn f V)))->derives J(real k(rn f V)(rn f W)(rn f R)H)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(E:derives G(BEx (price V)(real k(shift_term V)(shift_term W)(shift_term R)(Var 0)))).
 { destruct k;[exact(ArithmeticOriginalModelExistence.exists_model G V(Succ V))|exact(TypingProgram.build G V R(Succ W))|exact(CertificateLabels.build G V)|exact(DegreeCaps.build G V W R)|exact(DegreeProgram.exists_table G V W R)]. }
 eapply ex_elim;[exact E|];apply(use _ S (ArithmeticSourceModelWitnesses.under_binder G _) (Var 0));[eapply and_left,here|eapply and_right,here].
Qed.
Definition join G J K f g (m:mv G J f)(v:mv J K g):mv G K (fun j=>g(f j)).
Proof. intros A H;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(v _ (m _ H)). Qed.
Definition chosen n G (ks:nat->kind)(vs:env) W R (a:env):=forall j,j<n->
 (derives G(Le(a j)(price(vs j)))*derives G(real(ks j)(vs j)W R(a j)))%type.
Lemma collect n:forall G ks vs W R Z,
 (forall J f,mv G J f->forall a,chosen n J ks(mapped(rn f)vs)(rn f W)(rn f R)a->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction n as [|n IH];intros G ks vs W R Z use.
 - assert(idm:mv G G (fun i=>i)) by (intros A H;rewrite ArithmeticInductionSyntax.rename_identity;exact H).
   eapply ArithmeticFiniteChoiceConstruction.same_formula;[apply(use G (fun i=>i) idm (fun _=>Zero))|apply ArithmeticInductionSyntax.rename_identity].
   intros j h;lia.
 - eapply(IH G ks vs W R Z);intros J f m a previous.
   eapply(open_one (ks n) J (rn f(vs n))(rn f W)(rn f R));intros K g v h bound model.
   rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(use _ _ (join _ _ _ _ _ m v) (fun j=>if Nat.eq_dec j n then h else rn g(a j))).
   intros j hj;destruct(Nat.eq_dec j n)as [->|other].
   + rewrite !rename_term_comp in model;unfold price in bound;cbn [rename_term] in bound;rewrite rename_term_comp in bound;split;assumption.
   + destruct(previous j ltac:(lia))as [B P].
     pose proof(v _ B)as b;pose proof(v _ P)as p;rewrite real_ren in p;unfold mapped in p;rewrite !rename_term_comp in p.
     cbn [rename_formula] in b;change (derives K(Le(rn g(a j))(price(rn g(rn f(vs j)))))) in b;rewrite rename_term_comp in b.
     split;assumption.
Qed.
Definition kinds j:=match j with 0=>typing|1=>labels|2=>caps|_=>passes end.
Definition allocate G w vs Z
 (use:forall J f,mv G J f->forall R a,derives J(Le R(price(rn f w)))->derives J(RawViews.old(rn f w)R)->
 chosen 4 J kinds(mapped(rn f)vs)(rn f w)R a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(open_one raw G w Zero Zero);intros J f m R B raw0.
 eapply(collect 4 J kinds(mapped(rn f)vs)(rn f w)R);intros K g v a rows.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use _ _ (join _ _ _ _ _ m v)(rn g R)a).
 - pose proof(v _ B)as b;change (derives K(Le(rn g R)(price(rn g(rn f w))))) in b;rewrite rename_term_comp in b;exact b.
 - change (derives J(RawViews.old(rn f w)R)) in raw0;pose proof(v _ raw0)as M;rewrite (Allocation.old_ren (rn f w) R g),rename_term_comp in M;exact M.
 - intros j h;destruct(rows j h)as [bj mj];split.
   + unfold mapped;rewrite <-(rename_term_comp (vs j) g f);exact bj.
   + unfold mapped;rewrite <-(rename_term_comp (vs j) g f),<-(rename_term_comp w g f);exact mj.
Qed.
