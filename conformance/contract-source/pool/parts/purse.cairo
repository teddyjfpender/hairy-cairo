use starknet::ContractAddress;

#[starknet::interface]
pub trait IPlain<T> {
    fn held(self: @T, who: ContractAddress) -> u256;
    fn total(self: @T) -> u256;
}

#[starknet::interface]
pub trait IPurse<T> {
    fn held(self: @T, who: ContractAddress) -> u256;
    fn total(self: @T) -> u256;
    fn unit(self: @T) -> u8;
}

/// Balances with a limit, a hook and a constant that the contract chooses.
#[starknet::component]
pub mod PurseComponent {
    use core::num::traits::Bounded;
    use starknet::ContractAddress;
    use starknet::storage::{
        Map, StorageMapReadAccess, StorageMapWriteAccess, StoragePointerReadAccess, StoragePointerWriteAccess,
    };

    #[storage]
    pub struct Storage {
        pub limit: u256,
        pub total: u256,
        pub held: Map<ContractAddress, u256>,
    }

    #[event]
    #[derive(Drop, starknet::Event)]
    pub enum Event {
        Added: Added,
    }

    #[derive(Drop, starknet::Event)]
    pub struct Added {
        #[key]
        pub to: ContractAddress,
        pub amount: u256,
    }

    pub mod Errors {
        pub const FULL: felt252 = 'the purse is full';
    }

    pub trait Config {
        const UNIT: u8;
    }

    pub trait HooksTrait<TContractState> {
        fn before(ref self: ComponentState<TContractState>, to: ContractAddress, amount: u256) {}
        fn after(ref self: ComponentState<TContractState>, to: ContractAddress, amount: u256) {}
    }

    #[embeddable_as(PurseImpl)]
    impl Purse<TContractState, +HasComponent<TContractState>> of super::IPlain<ComponentState<TContractState>> {
        fn held(self: @ComponentState<TContractState>, who: ContractAddress) -> u256 {
            self.held.read(who)
        }

        fn total(self: @ComponentState<TContractState>) -> u256 {
            self.total.read()
        }
    }

    #[embeddable_as(PurseMixinImpl)]
    impl PurseMixin<
        TContractState, +HasComponent<TContractState>, impl Chosen: Config,
    > of super::IPurse<ComponentState<TContractState>> {
        fn held(self: @ComponentState<TContractState>, who: ContractAddress) -> u256 {
            Purse::held(self, who)
        }

        fn total(self: @ComponentState<TContractState>) -> u256 {
            Purse::total(self)
        }

        fn unit(self: @ComponentState<TContractState>) -> u8 {
            Chosen::UNIT
        }
    }

    #[generate_trait]
    pub impl InnerImpl<
        TContractState, +HasComponent<TContractState>, impl Hooks: HooksTrait<TContractState>,
    > of InnerTrait<TContractState> {
        fn start(ref self: ComponentState<TContractState>, limit: u256) {
            self.limit.write(limit);
        }

        fn add(ref self: ComponentState<TContractState>, to: ContractAddress, amount: u256) {
            Hooks::before(ref self, to, amount);
            let total = self.total.read();
            assert(total != Bounded::MAX, Errors::FULL);
            self.total.write(total + amount);
            self.held.write(to, self.held.read(to) + amount);
            self.emit(Added { to, amount });
            Hooks::after(ref self, to, amount);
        }
    }
}
