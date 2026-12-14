(** Eliminate a product in the full tagged syntax. The two saved
    certificates have separate type and grade contexts. The result is the
    actual full substitution selected in the receiving original checker. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require PhysicalWrites ProductLift.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction TypingViews.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptPassCertificateCost Require Pricing.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptProbeSeed Require SeedRows.
From AgreementIntegration Require AgreementRebase AgreementProductView.
From ManuscriptUntaggedEquality Require ErasedCut StagePrices.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticModelCarrier ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pair:=CertificateLabels.paired.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
(* a contains [n,D,E,domain grade code,codomain grade code,A,B,f,u,
   operator proof,operand proof,domain grade,codomain grade,product rank]. *)
Definition fn L K V H (a:nat->term) hf:=pair L K V H(a 0)(a 1)(a 2)(a 9)(a 7)hf(prod(a 3)(a 4)(a 5)(a 6))(a 13).
Definition arg L K V H (a:nat->term) hu:=pair L K V H(a 0)(a 1)(a 2)(a 10)(a 8)hu(a 5)(a 11).
Definition grades Q O (a:nat->term):=And(row Q O Natural[a 3;a 11])(And(row Q O Natural[a 4;a 12])(row Q O Maximum[Succ(a 11);a 12;a 13])).
Definition regs (a:nat->term) U i:=nth i[a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10;a 11;a 12;a 13;U]Zero.
Definition proof (a:nat->term):=node CApplication[a 3;a 4;a 5;a 6;a 7;a 8;a 9;a 10].
Definition posted L K V H (a:nat->term) hf hu U:=pair L K V H(a 0)(a 1)(a 2)(proof a)(ap(a 7)(a 8))(ap hf hu)U(a 12).
Definition cut W R (a:nat->term) U:=row W R Substitute[Zero;a 8;a 6;U].

Theorem from_cut G Q O S J Y N W R V H L K a hf hu U
 (raw:derives G(model Q O(Succ Q)))(dst:derives G(model W R(Succ W)))
 (small:derives G(TypingProgram.model S O(Succ Q)J))(six:derives G(TypingProgram.model V R(Succ W)H))
 (saved:derives G(CertificateLabels.model Y N))(labels:derives G(CertificateLabels.model L K))
 (qw:derives G(Le Q W))(sw:derives G(Le S W))(yw:derives G(Le Y W))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (operator:derives G(fn Y N S J a hf))(operand:derives G(arg Y N S J a hu))
 (numbers:derives G(grades Q O a))(sub:derives G(cut W R a U)):
 derives G(posted L K V H a hf hu U).
Proof.
 pose(q:=and_left _ _ _ numbers). pose(r:=and_left _ _ _(and_right _ _ _ numbers)).
 pose(m:=and_right _ _ _(and_right _ _ _ numbers)).
 pose(f:=and_left _ _ _ operator). pose(u:=and_left _ _ _ operand).
 pose(ft:=and_right _ _ _ operator). pose(ut:=and_right _ _ _ operand).
 pose(wide:=ArithmeticTermTowerBounds.increasing 256 G W).
 pose(copy:=fun xs=>AgreementRebase.store G Q O S J W R V H ArithmeticCheckerProgram.Rule xs raw dst qw small six
   (transitive _ _ _ _ sw(transitive _ _ _ _ wide vfit))).
 pose(mark:=fun c l=>SeedRows.label_copy G Y N L K c l saved labels (transitive _ _ _ _ yw(transitive _ _ _ _ wide lfit))).
 pose(old:=fun op xs=>ArithmeticModelCarrier.original_fact G Q W O R op xs qw raw dst).
 assert(bounds:Workspace.small G(regs a U)W).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];
   first[exact(Payment.within _ _ _ _ _ 3 sub)|exact(Payment.within _ _ _ _ _ 2 sub)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 f)sw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 f)sw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 2 f)sw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 3 f)sw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 4 f)sw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 6 f)sw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 3 u)sw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 4 u)sw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 5 u)sw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 q)qw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 0 r)qw)|
    exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 q)qw)|exact(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 r)qw)|
    destruct i;apply zero]. }
 apply(PhysicalWrites.write G W W R V H L K SubjectTags.application_case (regs a U) hf hu six labels vfit lfit bounds
  (transitive _ _ _ _(Payment.within _ _ _ _ _ 1 ft)yw)(transitive _ _ _ _(Payment.within _ _ _ _ _ 1 ut)yw)).
 - exact(and_intro _ _ _ (copy _ f)(and_intro _ _ _ (copy _ u)(eq_reflexivity _ _))).
 - exact(and_intro _ _ _ (old _ _ q)(and_intro _ _ _ (old _ _ r)(and_intro _ _ _ (old _ _ m)(and_intro _ _ _ sub(eq_reflexivity _ _))))).
 - exact(and_intro _ _ _ (mark _ _ ft)(and_intro _ _ _ (mark _ _ ut)(eq_reflexivity _ _))).
Qed.
Print Assumptions from_cut.

Lemma paired_ren L K V H n D E c t l T g f:rename_formula f(pair L K V H n D E c t l T g)=
 pair(rn f L)(rn f K)(rn f V)(rn f H)(rn f n)(rn f D)(rn f E)(rn f c)(rn f t)(rn f l)(rn f T)(rn f g).
Proof. unfold pair,CertificateLabels.paired,GradeInduction.typed,CertificateLabels.row;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.
Theorem from_scopes G Q O S J Y N base W R V H L K a hf hu Z
 (raw:derives G(model Q O(Succ Q)))(dst:derives G(model W R(Succ W)))
 (small:derives G(TypingProgram.model S O(Succ Q)J))(six:derives G(TypingProgram.model V R(Succ W)H))
 (saved:derives G(CertificateLabels.model Y N))(labels:derives G(CertificateLabels.model L K))
 (qb:derives G(Le Q base))(sb:derives G(Le S base))(yb:derives G(Le Y base))
 (room:derives G(Le(it StagePrices.raw base)W))
 (vfit:derives G(Le(PhysicalWrites.width W)V))(lfit:derives G(Le(PhysicalWrites.width W)L))
 (operator:derives G(fn Y N S J a hf))(operand:derives G(arg Y N S J a hu))(numbers:derives G(grades Q O a))
 (argument:derives G(row Q O Scope[a 0;a 8]))(body:derives G(row Q O Scope[Succ(a 0);a 6]))
 (use:forall I f U,mv G I f -> derives I(Le U(rn f W)) -> derives I(cut(rn f W)(rn f R)(act f a)U) ->
    derives I(posted(rn f L)(rn f K)(rn f V)(rn f H)(act f a)(rn f hf)(rn f hu)U) ->
    derives I(rename_formula f Z)):derives G Z.
Proof.
 pose(translated:=ArithmeticExistingRawSubstitution.construct G Q O W R (a 0)Zero(a 8)(a 6)raw dst
   (transitive _ _ _ _ (ErasedCut.target_fits G Q base qb)room) argument body(zero _ _)).
 eapply ex_elim;[exact translated|].
 match goal with |-derives (?F::?Ctx) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);
   pose(witness:=here Ctx F)end.
 pose(sub:=and_right _ _ _ witness).
 apply(use _ Datatypes.S (Var 0)m (and_left _ _ _ witness)sub).
 pose proof(m _ raw)as old;pose proof(m _ dst)as new;rewrite model_rename in old,new.
 pose proof(m _ small)as T;pose proof(m _ six)as T';rewrite TypingViews.model_ren in T,T'.
 pose proof(m _ saved)as M;pose proof(m _ labels)as M';rewrite ProductLift.labels_move in M,M'.
 pose(bw:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing StagePrices.raw G base)room).
 pose proof(m _ vfit)as V';pose proof(m _ lfit)as L';cbn[rename_formula]in V',L';
 unfold PhysicalWrites.width in V',L';rewrite ArithmeticTermTowerBounds.iterate_rename in V',L'.
 pose proof(m _ operator)as F;unfold fn in F;rewrite paired_ren,AgreementProductView.product_ren in F.
 pose proof(m _ operand)as A;unfold arg in A;rewrite paired_ren in A.
 pose proof(m _ numbers)as G';unfold grades in G';cbn[rename_formula]in G';rewrite !fact_rename in G'.
 eapply from_cut;[exact old|exact new|exact T|exact T'|exact M|exact M'|
 exact(m _ (transitive _ _ _ _ qb bw))|exact(m _ (transitive _ _ _ _ sb bw))|exact(m _ (transitive _ _ _ _ yb bw))|
 exact V'|exact L'|exact F|exact A|exact G'|exact sub].
Qed.
Theorem fits G z:derives G(Le(PhysicalWrites.width(it StagePrices.raw z))(it 16384 z)).
Proof. unfold PhysicalWrites.width;rewrite <-ArithmeticTermTowerBounds.iterate_add;
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. Qed.
Print Assumptions from_scopes.
Print Assumptions fits.
