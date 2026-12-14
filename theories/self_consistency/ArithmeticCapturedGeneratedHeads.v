(** Restrict generated calls of a literal application to binary body shapes.
    The actual source context pays the complete sort and variable cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticCapturedVariableTyping ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticDomainSyntax ArithmeticSourceTreeInduction ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaSelection ArithmeticSourceBinderPass ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceVariableRank ArithmeticTypedSourceImageContext ArithmeticFundedDeclarationLookup
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedDependentApplication ArithmeticCapturedSourceApplication ArithmeticCapturedSourceVariables ArithmeticCapturedSortTyping ArithmeticCapturedApplicationOrigin ArithmeticTypedHeadCases ArithmeticBinaryConstructors ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticSelectedSourceHistories.
Module ArithmeticCapturedGeneratedHeads.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation var:=(unary TVar).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation src:=ArithmeticSourceApplicationDeclarationOrigin.origin.
Local Abbreviation cert:=ArithmeticSourceTreeInduction.certificate.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation store:=ArithmeticCapturedIntermediate.room.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.

Local Abbreviation head:=ArithmeticBinaryConstructors.tag.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation prep:=ArithmeticCapturedSourceApplication.child_cases.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation cap:=ArithmeticCapturedApplicationOrigin.history.
Definition binary G Z s body:=forall J g shape a b,move G J g->derives J (Eq (rn g body)(ArithmeticCheckerProgram.binary (head shape) a b))->
 derives J (rename_formula g (ty Z (s 0)(s 1)(s 5)(s 6))).
Definition resources Q v s:=And (conditions Q)(And (Le (it 3413 v)(syntax_bound Q))(And (Le (it 3413 v)(normal_bound Q))(And (Le (s 0) v)(And (Le (s 1) v)(And (Le (s 5)(it 301 v))(Le (s 6)(it 301 v))))))).
Lemma resources_ren Q v s f:rename_formula f (resources Q v s)=resources (rename_parameters f Q)(rn f v)(act f s).
Proof. unfold resources;cbn [rename_formula];rewrite conditions_rename,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem reduce G e mid C Q Z v s b x h y j (T:cert G e)(O:src G e mid (s 0) C (s 1))(P:derives G (inc (at_model mid) Q))(S:derives G (inc Q Z))
 (B:derives G (resources Q v s))(R:derives G (row Q s b x h y j))(node:binary G Z s b):derives G (ty Z (s 0)(s 1)(s 5)(s 6)).
Proof.
 assert (tb:derives G (ty Q (Succ(s 0))(xt(s 1)(s 3)) b (s 4))) by (eapply and_left;get R).
 eapply (ArithmeticTypedHeadCases.cases G Q _ _ b (s 4) _ ltac:(get B) tb);[|exact node];intros J g var0 a m shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof (m _ B) as costs;rewrite resources_ren in costs;pose proof (m _ R) as r0;rewrite ArithmeticCapturedLowerEntry.row_ren in r0.
 pose proof (m _ S) as dest;rewrite ArithmeticTypedSourceTransfer.includes_rename in dest.
 eapply (ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters g Q)(rename_parameters g Z) ArithmeticNormalizedProgram.Typing _ dest).
 destruct var0.
 - eapply (ArithmeticCapturedSourceVariables.variable J (act g e)(moved g mid)(rn g C)(rename_parameters g Q)(rn g v)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j) a).
   + carry m T model_rename.
   + exact (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ m O).
   + pose proof (m _ P) as p0;rewrite ArithmeticTypedSourceTransfer.includes_rename,at_model_rename in p0;exact p0.
   + unfold ArithmeticCapturedSourceVariables.facts;repeat first [get costs|exact shape|exact r0|apply and_intro].
 - eapply (ArithmeticCapturedSortTyping.sort J (rename_parameters g Q)(rn g v)(act g s)(rn g b)(rn g x)(rn g h)(rn g y)(rn g j) a);first [get costs|exact shape|exact r0].
Qed.
Definition obligations G P Z v n D F V u z grade:=forall J f Q A B ca av cb bv body,
 move G J f->store J (rename_parameters f P) Q (rename_parameters f Z)(rn f v)->
 derives J (Eq cb (rn f grade))->derives J (Eq (rn f F)(lam A body))->
 forall K g x h y j,move J K g->
 derives K (row (rename_parameters g Q)(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j)->
 binary K (rename_parameters g(rename_parameters f Z))(act g(slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body).
Theorem preserve G e a b c r d i k w p wa wc wt wx v q j h u z F V (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (nodes:obligations G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13)):
 ArithmeticCapturedDependentApplication.preservation G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13).
Proof.
 pose proof (ArithmeticCapturedSourceVariables.origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [cert0 src0].
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as bound;destruct bound as [mp mz inc0 sw nw rs nr depth ctx].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as size.
 intros J f Q A B ca av cb bv body m place grade shape K g x d0 y dc mg row0.
 pose (q0:=rename_parameters g Q);pose (s0:=slots (rn f(p 2))(rn f(p 3))(rn f V) A B (rn f u)(rn f z) ca av cb bv).
 pose proof (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ m src0) as src1;pose proof (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ mg src1) as src2.
 pose proof (m _ cert0) as ct;rewrite model_rename in ct;pose proof (mg _ ct) as ct2;rewrite model_rename in ct2.
 eapply (reduce K (act g(act f e))(moved g(moved f w))(rn g(rn f(p 1))) q0 (rename_parameters g(rename_parameters f(at_model b)))(rn g(rn f v))(act g s0)(rn g body) x d0 y dc ct2 src2).
 - pose proof (mg _ (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ place)) as px;rewrite ArithmeticTypedSourceTransfer.includes_rename,!at_model_rename in px;exact px.
 - carry mg (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place) ArithmeticTypedSourceTransfer.includes_rename.
 - assert (cost:derives J (resources Q (rn f v) s0)).
   { unfold resources,s0,slots;cbn [nth];pose proof (m _ size) as sz;cbn [rename_formula] in sz;rewrite ArithmeticTermTowerBounds.iterate_rename in sz.
     repeat first [exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ place)|exact (m _ depth)|exact (m _ ctx)|get sz|apply and_intro]. }
   carry mg cost resources_ren.
 - exact row0.
 - exact (nodes J f Q A B ca av cb bv body m place grade shape K g x d0 y dc mg row0).
Qed.
Theorem application (child:prep) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(ArithmeticCheckerProgram.binary TApp f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))
 (node:forall J g k0 z0 f0 a0,move G J g->cap J (rn g v)(act g q)(act g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0->
 obligations J (at_model(moved g w))(at_model(moved g b))(rn g v)(rn g(p 2))(rn g(p 3))(rn g F)(rn g V)(rn g u)(rn g z)(rn g(p 13))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedDependentApplication.application child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA Nu).
 intros J g k0 z0 f0 a0 m hist.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 exact (preserve _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g F)(rn g V) o1 (node J g k0 z0 f0 a0 m hist)).
Qed.
End ArithmeticCapturedGeneratedHeads.
Print Assumptions ArithmeticCapturedGeneratedHeads.application.
