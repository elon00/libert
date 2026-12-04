import LeanVerify.Security
namespace LeanVerify
theorem libert_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : libertMint st amt val = some st') :
    st'.totalSupply <= libertMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold libertMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem libert_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : libertMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold libertMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
