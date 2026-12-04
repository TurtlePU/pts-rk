(** Lookup uses the old six telescope. Substitution uses the operator's
    product and the argument's subject; all intermediate rows are internal. *)
From Stdlib Require Import List.
From ManuscriptCompactRaw Require Bank.
From ManuscriptErasureShift Require Resources.
From ManuscriptSignedShift Require ShiftFrame.
From ManuscriptOperandScope Require Telescope Classifier.
From ManuscriptPassCompactLookup Require DonorLookup.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticFusedLookupIndex
 ArithmeticTermTowerBounds ArithmeticProjectedInputPrice ArithmeticSubstitutionModelRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma lookup_in G e U P b n D E i T (F:derives G(Resources.funded e))(out:derives G(model U P(Succ U)))
 (room:derives G(Le(it 188 b)U))(depth:derives G(Le n b))(ctx:derives G(Le D b))
 (wf:derives G(VariablePremises.wf(e 0)(e 1)n D E))(old:derives G(row(e 2)(e 3)Lookup[D;i;T])):
 derives G(row U P Lookup[D;i;T]).
Proof.
 pose(m:=ShiftFrame.scope_raw _ _ (Resources.base _ _ F)).
 pose(tel:=Telescope.from_wf _ _ _ _ _ F wf).
 pose(read:=Resources.old_mid _ _ _ _ F old).
 pose(range:=ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ m tel read).
 pose proof(DonorLookup.price G n D b depth ctx)as paid;rewrite DonorLookup.levels_value in paid.
 exact(DonorLookup.from_donors _ _ _ _ _ _ _ _ _ _ _ m m out tel read range(transitive _ _ _ _ paid room)).
Qed.
Theorem lookup G V H W R U P b n D E i T
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(out:derives G(model U P(Succ U)))
 (room:derives G(Le(it 188 b)U))(depth:derives G(Le n b))(ctx:derives G(Le D b))
 (wf:derives G(VariablePremises.wf V H n D E))(old:derives G(row W R Lookup[D;i;T])):
 derives G(row U P Lookup[D;i;T]).
Proof.
 eapply(Bank.with_donor _ _ _ _ _ _ raw six);intros J f e m ev eh ew er F;rewrite fact_rename.
 pose proof(m _ out)as dst;rewrite model_rename in dst.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(m _ wf)as tel;rewrite VariablePremises.wf_ren,<-ev,<-eh in tel.
 pose proof(m _ old)as read;rewrite fact_rename in read;cbn[map rename_term]in read;rewrite <-ew,<-er in read.
 exact(lookup_in _ _ _ _ _ _ _ _ _ _ F dst fee(m _ depth)(m _ ctx)tel read).
Qed.

Lemma substitute_in G e U P z n D E p f ac bc A B g q u i y
 (F:derives G(Resources.funded e))(out:derives G(model U P(Succ U)))(room:derives G(Le(it 153 z)U))
 (dn:derives G(Le n z))(body:derives G(Le B z))(arg:derives G(Le u z))
 (fn:derives G(typed(e 0)(e 1)n D E p f(prod ac bc A B)g))(op:derives G(typed(e 0)(e 1)n D E q u A i))
 (cut:derives G(row(e 2)(e 3)Substitute[Zero;u;B;y])):derives G(row U P Substitute[Zero;u;B;y]).
Proof.
 pose(m:=ShiftFrame.scope_raw _ _ (Resources.base _ _ F)).
 pose(product:=and_right _ _ _(Classifier.scope _ e _ _ _ _ _ _ _ F fn)).
 pose(us:=and_left _ _ _(Classifier.scope _ e _ _ _ _ _ _ _ F op)).
 pose(bs:=and_right _ _ _(ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ n _ B m product)).
 pose(rec:=Resources.old_mid _ _ _ _ F cut).
 exact(ArithmeticSubstitutionModelRecovery.recover _ _ _ _ _ z n Zero u B y m out
  (transitive _ _ _ _(ArithmeticProjectedInputPrice.raw_cost _ z z(reflexive _ _))room)(zero _ _)bs us rec dn body arg).
Qed.
Theorem substitute G V H W R U P z n D E p f ac bc A B g q u i y
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(out:derives G(model U P(Succ U)))
 (room:derives G(Le(it 153 z)U))(dn:derives G(Le n z))(body:derives G(Le B z))(arg:derives G(Le u z))
 (fn:derives G(typed V H n D E p f(prod ac bc A B)g))(op:derives G(typed V H n D E q u A i))
 (cut:derives G(row W R Substitute[Zero;u;B;y])):derives G(row U P Substitute[Zero;u;B;y]).
Proof.
 eapply(Bank.with_donor _ _ _ _ _ _ raw six);intros J rho e m ev eh ew er F;rewrite fact_rename.
 pose proof(m _ out)as dst;rewrite model_rename in dst.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(m _ fn)as pr;pose proof(m _ op)as kid;unfold typed in pr,kid;rewrite fact_rename in pr,kid;cbn[map rename_term]in pr,kid.
 rewrite <-ev,<-eh in pr,kid.
 unfold prod,ap,sort in pr;repeat rewrite ArithmeticBinaryConstructors.binary_rename in pr;repeat rewrite ArithmeticArgumentPruning.unary_rename in pr.
 pose proof(m _ cut)as sub;rewrite fact_rename in sub;cbn[map rename_term]in sub;rewrite <-ew,<-er in sub.
 exact(substitute_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F dst fee(m _ dn)(m _ body)(m _ arg)pr kid sub).
Qed.
Print Assumptions lookup.
Print Assumptions substitute.
