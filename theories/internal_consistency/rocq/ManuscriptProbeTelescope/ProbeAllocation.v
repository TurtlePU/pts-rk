(** Three actual bounded table witnesses for oldest-variable weakening and
    the fresh application. The public eliminator keeps the caller's context. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDomainSyntax
 ArithmeticBoundedBlockMapping ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeTelescope Require Import ProbeSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term. Local Abbreviation rn:=rename_term.
Local Abbreviation cap x:=(ArithmeticFiniteSetActions.capacity(Succ x)).
Lemma middle_ren V W f:rn f(middle V W)=middle(rn f V)(rn f W).
Proof. unfold middle;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma receiver_ren V W f:rn f(receiver V W)=receiver(rn f V)(rn f W).
Proof. unfold receiver;rewrite ArithmeticTermTowerBounds.iterate_rename,middle_ren;reflexivity. Qed.
Lemma reserve_ren V W f:rn f(reserve V W)=reserve(rn f V)(rn f W).
Proof. unfold reserve;rewrite ArithmeticTermTowerBounds.iterate_rename,receiver_ren;reflexivity. Qed.
Local Opaque middle receiver reserve.
Definition with_six V H W R X P c s:=BEx(reserve V W)
 (ready(params(sh V)(sh H)(sh W)(sh R)(sh X)(sh P)(Var 0))(sh c)(sh s)).
Definition with_receiver V H W R X c s:=BEx(reserve V W)
 (with_six(sh V)(sh H)(sh W)(sh R)(sh X)(Var 0)(sh c)(sh s)).
Definition result V H W R c s:=BEx(reserve V W)
 (with_receiver(sh V)(sh H)(sh W)(sh R)(Var 0)(sh c)(sh s)).
Local Lemma enlarge G a b A (H:derives G(Le a b))(D:derives G(BEx a A)):derives G(BEx b A).
Proof. eapply ex_elim;[exact D|];apply ArithmeticDomainDeductions.fresh_exists,and_intro.
 - eapply transitive;[exact(and_left _ _ _(here _ _))|apply under;exact(renaming _ _ S H)].
 - exact(and_right _ _ _(here _ _)).
Qed.
Local Ltac pushed d:=apply under;apply (ArithmeticBoundedQuantifierBlocks.push 1);exact d.
Local Ltac raise_fact d:=let h:=fresh in
 lazymatch type of d with derives _ ?F=> match goal with |-derives ?J _=>assert(h:derives J(shift_formula F)) by (pushed d) end end;
 unfold shift_formula in h;rewrite ?TypingViews.model_ren,?model_rename,?receiver_ren,?middle_ren in h;
 cbn [rename_formula rename_term] in h;rewrite ?middle_ren,?receiver_ren in h;exact h.
Section Tables.
Variables (G:list formula)(V H W R c s:term).
Hypotheses (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (C:derives G(Le c V))(S0:derives G(Le s V)).
Local Lemma last X P (mid:derives G(model(middle V W)X(Succ(middle V W))))
 (dst:derives G(model(receiver V W)P(Succ(receiver V W)))):derives G(with_six V H W R X P c s).
Proof.
 unfold with_six;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|eapply enlarge;
 [exact(capacity_room G V W _ (reflexive _ _))|exact(TypingProgram.build G(receiver V W)P(Succ(receiver V W)))]].
 apply prepare;first[raise_fact raw|raise_fact six|raise_fact C|raise_fact S0|raise_fact mid|raise_fact dst|
 match goal with |-derives (?A::?J) _=>pose proof(here J A) as m;unfold shift_term in m;cbn [rename_term] in m;rewrite !receiver_ren in m;exact m end].
Qed.
End Tables.
Local Lemma second G V H W R c s X (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (C:derives G(Le c V))(S0:derives G(Le s V))(mid:derives G(model(middle V W)X(Succ(middle V W)))):
 derives G(with_receiver V H W R X c s).
Proof.
 unfold with_receiver;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|eapply enlarge;
 [exact(capacity_room G V W _ (reflexive _ _))|exact(ArithmeticOriginalModelExistence.exists_model G(receiver V W)(Succ(receiver V W)))]].
 apply last;first[raise_fact raw|raise_fact six|raise_fact C|raise_fact S0|raise_fact mid|
 match goal with |-derives (?A::?J) _=>pose proof(here J A) as m;unfold shift_term in m;cbn [rename_term] in m;rewrite !receiver_ren in m;exact m end].
Qed.
Local Transparent middle receiver.
Theorem construct G V H W R c s (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (C:derives G(Le c V))(S0:derives G(Le s V)):derives G(result V H W R c s).
Proof.
 unfold result;eapply(ArithmeticBoundedBlockMapping.map_block 1);[|eapply enlarge;
 [exact(capacity_room G V W _ (ArithmeticTermTowerBounds.increasing 256 G(middle V W)))|
 exact(ArithmeticOriginalModelExistence.exists_model G(middle V W)(Succ(middle V W)))]].
 apply second;first[raise_fact raw|raise_fact six|raise_fact C|raise_fact S0|
 match goal with |-derives (?A::?J) _=>pose proof(here J A) as m;unfold shift_term in m;cbn [rename_term] in m;rewrite !middle_ren in m;exact m end].
Qed.
Theorem from_typing G V H W R n D E c s A g (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (t:derives G(GradeInduction.typed V H n D E c s A g)):derives G(result V H W R c s).
Proof. exact(construct G V H W R c s raw six (Workspace.field _ _ _ _ _ 3 t)(Workspace.field _ _ _ _ _ 4 t)). Qed.
Local Abbreviation up3:= (rn (fun i=>3+i)).
Local Lemma triple t:sh(sh(sh t))=up3 t.
Proof. unfold shift_term;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma block V H W R c s:result V H W R c s=
 ArithmeticBoundedQuantifierBlocks.exists_block 3(reserve V W)
 (ready(params(up3 V)(up3 H)(up3 W)(up3 R)(Var 2)(Var 1)(Var 0))(up3 c)(up3 s)).
Proof. unfold result,with_receiver,with_six;cbn [ArithmeticBoundedQuantifierBlocks.exists_block];
 rewrite !triple;unfold shift_term;rewrite !reserve_ren;reflexivity. Qed.
Theorem use G V H W R c s Z (D:derives G(result V H W R c s))
 (handle:forall J f X P T,TypingViews.moves G J f->
  derives J(Le X(reserve(rn f V)(rn f W)))->derives J(Le P(reserve(rn f V)(rn f W)))->
  derives J(Le T(reserve(rn f V)(rn f W)))->
  derives J(ready(params(rn f V)(rn f H)(rn f W)(rn f R)X P T)(rn f c)(rn f s))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 rewrite block in D;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact D].
 apply(handle _ (fun i=>3+i)(Var 2)(Var 1)(Var 0)).
 - intros A f;apply under,ArithmeticBoundedQuantifierBlocks.push,f.
 - apply under;rewrite <-reserve_ren;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;rewrite <-reserve_ren;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;rewrite <-reserve_ren;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply here.
Qed.
Print Assumptions construct.
Print Assumptions from_typing.
Print Assumptions use.
