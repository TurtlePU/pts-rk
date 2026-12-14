(** A selected-source client receives the fixed two source books and full
    subtree validity at the literal physical mark, after all allocations. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize
 ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedIndexedLaunch ArithmeticFusedSelectedIndexedBasis
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedAccepted.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation path X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin.
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)).
Local Abbreviation report:=ArithmeticFusedSelectedIndexedLaunch.report. Local Abbreviation ask:=ArithmeticFusedSelectedIndexedBasis.prices.
Definition accepted G X Z P (w p:fs) D V T y m d oh th g h result:=
 forall K f w' base Q U,mv G K f->(forall j,j<>14->w' j=rn f(w j))->(forall j,base j=rn f(p j))->
 let Y:=ren f X in let Z':=rn f Z in let Pf:=rp f P in let o:=observer base Q U(cap Y w') in
 derives K(path Y w')->derives K(fund Y Pf w')->derives K(book Y Z' Pf w' Q)->derives K(aux Y Z' w' U)->
 derives K(origin Y Z' w' o(rn f D)(rn f V)(rn f T)(rn f y)(rn f m)(rn f d)(rn f oh)(rn f th)(rn f g)(rn f h))->
 derives K(good o(w' 3)(rn f y)(rn f m))->derives K(ArithmeticFusedPathDeclarationVariableLaw.law Y w')->derives K(rename_formula f result).
Definition license G X Z P (w:fs) D V T y m d oh th g h:=
 forall K f w' base Q U,mv G K f->(forall j,j<>14->w' j=rn f(w j))->
 let Y:=ren f X in let Z':=rn f Z in let Pf:=rp f P in let o:=observer base Q U(cap Y w') in
 derives K(aux Y Z' w' U)->derives K(origin Y Z' w' o(rn f D)(rn f V)(rn f T)(rn f y)(rn f m)(rn f d)(rn f oh)(rn f th)(rn f g)(rn f h))->ask K Y Pf w' o.
Definition pay G X Z P w p D V T y m d oh th g h result
 (declaration:derives G(ArithmeticFusedPathDeclarationVariableLaw.law X w))(price:license G X Z P w D V T y m d oh th g h)(use:accepted G X Z P w p D V T y m d oh th g h result):report G X Z P w p D V T y m d oh th g h result.
Proof. intros K f w' base Q U later ew ep;cbn zeta;intros path0 paid table more root reply.
 eapply(use K f w' base Q U later ew ep);[exact path0|exact paid|exact table|exact more|exact root|exact(reply(price K f w' base Q U later ew more root))|].
 pose proof(later _ declaration)as pr;rewrite ArithmeticFusedPathDeclarationVariableLaw.law_ren in pr;erewrite ArithmeticFusedPathDeclarationVariableLaw.law_ext;[exact pr|exact ew]. Defined.
End ArithmeticFusedSelectedIndexedAccepted.
Print Assumptions ArithmeticFusedSelectedIndexedAccepted.pay.
